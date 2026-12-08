import AggarwalHuang.StrictSlopeVelocity
import AggarwalHuang.WeakELToClassical

/-!
# Classical Inverse-Height PDE for Strict-Slope Hydrodynamic Limits

This module completes Step 3 and Step 4 of the strict-slope Euler–Lagrange PDE pipeline:
1. **Joint continuity & weak `y`-derivative (`continuousOn_invertedHeight_of_biLip`,
   `invHeightWeakDy_props`)**: On any open set `Ω ⊆ (0, 1) × (0, L^(3/2))` where the inverse
   height `G_inv(t, y) := invertedHeight (ν (clampUnitTime t)) y` is vertically bi-Lipschitz
   with constants `0 < c_lo ≤ c_hi`, `G_inv` is jointly continuous on `Ω`, its Borel-measurable
   right upper Dini derivative `g_y := invHeightWeakDy ν Ω` satisfies `c_lo ≤ -g_y ≤ c_hi`
   everywhere on `Ω`, represents `G_inv(t, y₁) - G_inv(t, y₂) = ∫_{y₁}^{y₂} (-g_y(t, y)) dy`
   via `measure_of_lipschitz_antitone_tail` and Vitali differentiation, and is the weak
   `y`-derivative of `G_inv` on every open box compactly inside `Ω`.
2. **Rank-coordinate perturbation (`rankPerturbation_regular`, `rankPerturbation_cube_diff`,
   `rankPerturbation_benamouBrenier_bound`)**: For `φ ∈ C^∞_c(B)` and small `|ε| ≤ ε₀`,
   the pushforward competitor `ν_ε(t) := (G_inv(t, ·) + ε φ(t, ·))_* Leb|_{(0, M)}` is a
   `TallBridgeRegularLimit`, satisfies the exact zero-Rademacher cubic-density difference formula
   `∫₀¹ ∫ (ρ_ε³ - ρ³) = ∫_{B_tx} ((-g_y - ε φ_y)⁻² - (-g_y)⁻²)`, and has Benamou–Brenier dual
   action bounded by `K_ν + ε ∫_{B_tx} v φ_t + (ε² / 2) ∫_{B_tx} φ_t²`.
3. **Weak Euler–Lagrange & Classical Upgrade (`strictSlope_limit_solves_inverseHeight_PDE`)**:
   Combining the competitor inequality from `strictSlope_variational_optimality` with an exact
   rational second-order expansion as `ε → 0±` yields the weak nonlinear Euler–Lagrange equation
   `∫ (v φ_t + inverseHeightFlux (g_y) φ_y) = 0`, and `weakEL_to_classical_inverseHeight`
   upgrades `G_inv` to a classical `C²` solution of `SatisfiesInverseHeightEquation` on `Ω`.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology Interval RealInnerProductSpace BoundedContinuousFunction

noncomputable section

/-! ### Part 1: Chain Rule for `SmoothCompactTest` along a Differentiable Curve -/

/-- Chain rule `d/dt [ψ t (γ t)] = ∂_t ψ (t, γ t) + ∂_x ψ (t, γ t) * γ'(t)` for any
`SmoothCompactTest ψ` and any curve `γ` differentiable at `t₀`. -/
private lemma hasDerivAt_smoothCompactTest_comp_curve {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ)
    {γ : ℝ → ℝ} {γ' t₀ : ℝ} (hγ : HasDerivAt γ γ' t₀) :
    HasDerivAt (fun t => ψ t (γ t))
      (deriv (fun s => ψ s (γ t₀)) t₀ + deriv (ψ t₀) (γ t₀) * γ') t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hT : Tendsto (slope (fun s => ψ s (γ t₀)) t₀) (𝓝[≠] t₀) (𝓝 (deriv (fun s => ψ s (γ t₀)) t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp ((hψ.hTimeCD (γ t₀)).differentiable (by norm_num) t₀).hasDerivAt)
  have hγSlope : Tendsto (slope γ t₀) (𝓝[≠] t₀) (𝓝 γ') := hasDerivAt_iff_tendsto_slope.mp hγ
  have hγCont : Tendsto γ (𝓝[≠] t₀) (𝓝 (γ t₀)) := hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- Spatial mean-value factor `q(t)`: `ψ t (γ t) - ψ t (γ t₀) = q(t) * (γ t - γ t₀)`
  have hMVT (t : ℝ) : ∃ ξ ∈ Set.uIcc (γ t₀) (γ t),
      ψ t (γ t) - ψ t (γ t₀) = deriv (ψ t) ξ * (γ t - γ t₀) := by
    rcases lt_trichotomy (γ t₀) (γ t) with hlt | heq | hgt
    · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (ψ t) hlt
        ((hψ.hSpaceCD t).continuous.continuousOn)
        (fun x _ => ((hψ.hSpaceCD t).differentiable (by norm_num) x).differentiableWithinAt)
      refine ⟨ξ, ?_, ?_⟩
      · rw [Set.uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hξ
      · rw [hEq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    · refine ⟨γ t₀, by rw [heq, Set.uIcc_self]; exact Set.mem_singleton _, by rw [heq, sub_self, sub_self, mul_zero]⟩
    · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (ψ t) hgt
        ((hψ.hSpaceCD t).continuous.continuousOn)
        (fun x _ => ((hψ.hSpaceCD t).differentiable (by norm_num) x).differentiableWithinAt)
      refine ⟨ξ, ?_, ?_⟩
      · rw [Set.uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hξ
      · have hNe : γ t₀ - γ t ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have h1 := congrArg (· * (γ t₀ - γ t)) hEq
        rw [div_mul_cancel₀ _ hNe] at h1
        linarith only [h1]
  choose ξ hξMem hξEq using hMVT
  have hξTend : Tendsto ξ (𝓝[≠] t₀) (𝓝 (γ t₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hγCont) ε hε] with t ht
    rw [Real.dist_eq] at ht ⊢
    have hIn := hξMem t
    rw [Set.mem_uIcc] at hIn
    rcases hIn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact (sub_le_sub_right h2 (γ t₀)).trans_lt ((le_abs_self _).trans_lt ht)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
      exact (sub_le_sub_left h1 (γ t₀)).trans_lt (by rw [abs_sub_comm] at ht; exact (le_abs_self _).trans_lt ht)
  have hIdTend : Tendsto (fun t : ℝ => t) (𝓝[≠] t₀) (𝓝 t₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDxTend : Tendsto (fun t => deriv (ψ t) (ξ t)) (𝓝[≠] t₀) (𝓝 (deriv (ψ t₀) (γ t₀))) :=
    (hψ.hCont1.continuousAt (x := (t₀, γ t₀))).tendsto.comp (hIdTend.prodMk_nhds hξTend)
  have hSum := hT.add (hDxTend.mul hγSlope)
  refine hSum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hNe : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  simp only [slope_def_field]
  have hSplit : ψ t (γ t) - ψ t₀ (γ t₀) = (ψ t (γ t₀) - ψ t₀ (γ t₀)) + (ψ t (γ t) - ψ t (γ t₀)) := by ring
  rw [hSplit, hξEq t]
  field_simp [hNe]

/-! ### Part 2: Continuity and Weak `y`-Derivative of Vertically Bi-Lipschitz `G_inv` -/

set_option maxHeartbeats 12000000 in
/-- On any open set `Ω ⊆ (0, 1) × (0, L^(3/2))` where `G_inv` is vertically bi-Lipschitz
with constants `0 < c_lo ≤ c_hi`, `G_inv` is jointly continuous on `Ω`. -/
theorem continuousOn_invertedHeight_of_biLip {L : ℝ} {G_end H_end : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G_end H_end ν)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩSub : Ω ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ)))
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    (hBiLip : ∀ t y₁ y₂ : ℝ, (t, y₁) ∈ Ω → (t, y₂) ∈ Ω → y₁ ≤ y₂ →
      c_lo * (y₂ - y₁) ≤
        invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ∧
      invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ≤
        c_hi * (y₂ - y₁)) :
    ContinuousOn (fun p : ℝ × ℝ => invertedHeight (ν (clampUnitTime p.1)) p.2) Ω := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
  let T (t x : ℝ) : ℝ := (ν (clampUnitTime t)).real (Ici x)
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  have hTailCont : ContinuousOn (Function.uncurry T) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    continuousOn_tail_of_regularLimit hL hReg
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    have hSliceCont : Continuous (T t) :=
      ContinuousOn.comp_continuous (g := Function.uncurry T) (f := fun x : ℝ => (t, x))
        hTailCont (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
    invertedHeight_tail_iff_and_map hM0 hRsPos (hReg.total (clampUnitTime t))
      (hSupp (clampUnitTime t)) hSliceCont
  intro ⟨t₀, y₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r₀, hr₀Pos, hBallSub⟩ := Metric.isOpen_iff.mp hΩ (t₀, y₀) hp₀
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  let δ : ℝ := min (r₀ / 2) (ε / (4 * c_hi))
  have hδPos : 0 < δ := lt_min (half_pos hr₀Pos) (by positivity)
  have hPlusMem : (t₀, y₀ + δ) ∈ Ω := hBallSub (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hδPos, max_eq_right hδPos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₀Pos))
  have hMinusMem : (t₀, y₀ - δ) ∈ Ω := hBallSub (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left,
      abs_neg, abs_of_pos hδPos, max_eq_right hδPos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₀Pos))
  let x₀ : ℝ := G_inv (t₀, y₀)
  have ht₀Ioo : t₀ ∈ Ioo (0 : ℝ) 1 := (hΩSub hp₀).1
  have hStepHi : G_inv (t₀, y₀ - δ) - x₀ ≤ ε / 4 := by
    have h1 := (hBiLip t₀ (y₀ - δ) y₀ hMinusMem hp₀ (by linarith)).2
    have h2 : c_hi * δ ≤ ε / 4 := by
      have hδ2 : δ ≤ ε / (4 * c_hi) := min_le_right _ _
      calc c_hi * δ ≤ c_hi * (ε / (4 * c_hi)) := mul_le_mul_of_nonneg_left hδ2 hchiPos.le
        _ = ε / 4 := by field_simp [hchiPos.ne']
    linarith only [h1, h2]
  have hStepLo : x₀ - G_inv (t₀, y₀ + δ) ≤ ε / 4 := by
    have h1 := (hBiLip t₀ y₀ (y₀ + δ) hp₀ hPlusMem (by linarith)).2
    have h2 : c_hi * δ ≤ ε / 4 := by
      have hδ2 : δ ≤ ε / (4 * c_hi) := min_le_right _ _
      calc c_hi * δ ≤ c_hi * (ε / (4 * c_hi)) := mul_le_mul_of_nonneg_left hδ2 hchiPos.le
        _ = ε / 4 := by field_simp [hchiPos.ne']
    linarith only [h1, h2]
  have hAntiT₀ : Antitone (T t₀) := fun a b hab => by
    haveI : IsFiniteMeasure (ν (clampUnitTime t₀)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    exact measureReal_mono (Ici_subset_Ici.mpr hab) (measure_ne_top _ _)
  have hLeftTail : y₀ + δ ≤ T t₀ (x₀ - ε / 2) := by
    have hLe : x₀ - ε / 2 ≤ G_inv (t₀, y₀ + δ) := by linarith only [hStepLo, hε]
    exact ((hSlice t₀ ht₀Ioo).2.1 (x₀ - ε / 2) (y₀ + δ) (hΩSub hPlusMem).2).mp hLe
  have hRightTail : T t₀ (x₀ + ε / 2) < y₀ - δ / 2 := by
    have hLt : G_inv (t₀, y₀ - δ) < x₀ + ε / 2 := by linarith only [hStepHi, hε]
    have hNot : ¬ (y₀ - δ ≤ T t₀ (x₀ + ε / 2)) := fun h =>
      not_le_of_gt hLt (((hSlice t₀ ht₀Ioo).2.1 (x₀ + ε / 2) (y₀ - δ) (hΩSub hMinusMem).2).mpr h)
    linarith only [not_le.mp hNot, hδPos]
  -- By continuity of `T` in `t`, keep `T s (x₀ - ε/2) > y₀ + δ/2` and `T s (x₀ + ε/2) < y₀ - δ/4`
  have hContL : ContinuousAt (fun s => T s (x₀ - ε / 2)) t₀ :=
    (hTailCont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀Ioo, mem_univ _⟩)).comp
      (continuous_id.prodMk continuous_const).continuousAt
  have hContR : ContinuousAt (fun s => T s (x₀ + ε / 2)) t₀ :=
    (hTailCont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀Ioo, mem_univ _⟩)).comp
      (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨η₁, hη₁Pos, hη₁⟩ := Metric.continuousAt_iff.mp hContL (δ / 4) (by positivity)
  obtain ⟨η₂, hη₂Pos, hη₂⟩ := Metric.continuousAt_iff.mp hContR (δ / 4) (by positivity)
  let η : ℝ := min (min η₁ η₂) (δ / 4)
  have hηPos : 0 < η := lt_min (lt_min hη₁Pos hη₂Pos) (by positivity)
  refine ⟨η, hηPos, fun ⟨s, y⟩ hsy hDist => ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hDist
  have hsIoo : s ∈ Ioo (0 : ℝ) 1 := (hΩSub hsy).1
  have hyIoo : y ∈ Ioo 0 M := (hΩSub hsy).2
  have h1 := hη₁ (show dist s t₀ < η₁ by
    rw [Real.dist_eq]; exact hDist.1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 := hη₂ (show dist s t₀ < η₂ by
    rw [Real.dist_eq]; exact hDist.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hyClose : |y - y₀| < δ / 4 := hDist.2.trans_le (min_le_right _ _)
  rw [abs_lt] at hyClose
  have hGe : x₀ - ε / 2 ≤ G_inv (s, y) := by
    refine ((hSlice s hsIoo).2.1 (x₀ - ε / 2) y hyIoo).mpr ?_
    linarith only [hLeftTail, h1.1, hyClose.2, hδPos]
  have hLe : G_inv (s, y) ≤ x₀ + ε / 2 := by
    by_contra! hGt
    have hTGe : y ≤ T s (x₀ + ε / 2) := ((hSlice s hsIoo).2.1 (x₀ + ε / 2) y hyIoo).mp hGt.le
    linarith only [hTGe, hRightTail, h2.2, hyClose.1, hδPos]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hGe, hε], by linarith only [hLe, hε]⟩

/-- Canonical Borel-measurable weak `y`-derivative of `G_inv` on open `Ω` defined via the
right upper Dini difference quotient. -/
def invHeightWeakDy (ν : UnitTime → Measure ℝ) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  -(Filter.limsup (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
    (Ω.indicator (fun q => invertedHeight (ν (clampUnitTime q.1)) q.2) p -
     Ω.indicator (fun q => invertedHeight (ν (clampUnitTime q.1)) q.2)
       (p.1, p.2 + 1 / ((m : ℝ) + 1))))) atTop).toReal

/-- Helper: if `f` is continuous on an open set `Ω`, then `Ω.indicator f` is Borel measurable. -/
private lemma measurable_indicator_of_continuousOn_isOpen {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {Ω : Set α} (hΩ : IsOpen Ω)
    {f : α → ℝ} (hf : ContinuousOn f Ω) : Measurable (Ω.indicator f) := by
  classical
  have hBorel : @Measurable α ℝ _ (borel ℝ) (Ω.indicator f) := by
    refine measurable_generateFrom fun U hU => ?_
    have hEq : Ω.indicator f ⁻¹' U = (Ω ∩ f ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Ωᶜ else ∅) := by
      ext x; simp only [mem_preimage, mem_union, mem_inter_iff]
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx, hx, false_and, false_or]
        split_ifs with h0
        · simp [h0, hx]
        · simp [h0]
    rw [hEq]
    refine (hf.isOpen_inter_preimage hΩ hU).measurableSet.union ?_
    split_ifs
    · exact hΩ.measurableSet.compl
    · exact MeasurableSet.empty
  rwa [← BorelSpace.measurable_eq] at hBorel

/-- Full properties of `g_y := invHeightWeakDy ν Ω`:
1. Borel measurable on `ℝ × ℝ`,
2. Pointwise bounds `c_lo ≤ -g_y p ≤ c_hi` for EVERY `p ∈ Ω`,
3. Vertical FTC `G_inv (t, y₁) - G_inv (t, y₂) = ∫ y in Ioo y₁ y₂, (-g_y (t, y))` on every
   vertical segment `{t} ×ˢ Icc y_a y_b ⊆ Ω`,
4. Weak `y`-derivative `∫ g_y * ψ = -(∫ G_inv * ∂_y ψ)` for every `ψ ∈ C^∞_c(B)` on every open
   box `B = Ioo t_a t_b ×ˢ Ioo y_a y_b` with `Icc t_a t_b ×ˢ Icc y_a y_b ⊆ Ω`. -/
theorem invHeightWeakDy_props {L : ℝ} {G_end H_end : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G_end H_end ν)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩSub : Ω ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ)))
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    (hBiLip : ∀ t y₁ y₂ : ℝ, (t, y₁) ∈ Ω → (t, y₂) ∈ Ω → y₁ ≤ y₂ →
      c_lo * (y₂ - y₁) ≤
        invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ∧
      invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ≤
        c_hi * (y₂ - y₁)) :
    let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
    let g_y : ℝ × ℝ → ℝ := invHeightWeakDy ν Ω
    Measurable g_y ∧
    (∀ p ∈ Ω, c_lo ≤ -g_y p ∧ -g_y p ≤ c_hi) ∧
    (∀ t y_a y_b : ℝ, y_a < y_b → (∀ y ∈ Icc y_a y_b, (t, y) ∈ Ω) →
      ∀ y₁ y₂ : ℝ, y₁ ∈ Icc y_a y_b → y₂ ∈ Icc y_a y_b → y₁ ≤ y₂ →
        G_inv (t, y₁) - G_inv (t, y₂) = ∫ y in Ioo y₁ y₂, (-g_y (t, y))) ∧
    (∀ t_a t_b y_a y_b : ℝ, t_a < t_b → y_a < y_b → Icc t_a t_b ×ˢ Icc y_a y_b ⊆ Ω →
      ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo t_a t_b ×ˢ Ioo y_a y_b →
        (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, G_inv p * fderiv ℝ ψ p (0, 1))) := by
  intro G_inv g_y
  have hGCont : ContinuousOn G_inv Ω :=
    continuousOn_invertedHeight_of_biLip hL hReg hΩ hΩSub hclo hchi hBiLip
  have hIndMeas : Measurable (Ω.indicator G_inv) :=
    measurable_indicator_of_continuousOn_isOpen hΩ hGCont
  have hgyMeas : Measurable g_y := by
    unfold g_y invHeightWeakDy
    refine (Measurable.limsup fun m : ℕ => ?_).ennreal_toReal.neg
    have hShift : Measurable (fun p : ℝ × ℝ => (p.1, p.2 + 1 / ((m : ℝ) + 1))) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact (measurable_const.mul (hIndMeas.sub (hIndMeas.comp hShift))).ennreal_ofReal
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  have hBnd (p : ℝ × ℝ) (hp : p ∈ Ω) : c_lo ≤ -g_y p ∧ -g_y p ≤ c_hi := by
    obtain ⟨r, hrPos, hBall⟩ := Metric.isOpen_iff.mp hΩ p hp
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    have hEv : ∀ᶠ m : ℕ in atTop,
        ENNReal.ofReal c_lo ≤ ENNReal.ofReal (((m : ℝ) + 1) *
          (Ω.indicator G_inv p - Ω.indicator G_inv (p.1, p.2 + 1 / ((m : ℝ) + 1)))) ∧
        ENNReal.ofReal (((m : ℝ) + 1) *
          (Ω.indicator G_inv p - Ω.indicator G_inv (p.1, p.2 + 1 / ((m : ℝ) + 1)))) ≤
          ENNReal.ofReal c_hi := by
      refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
      have hmPos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hStepLt : 1 / ((m : ℝ) + 1) < r := by
        rw [div_lt_iff₀ hmPos]
        have h1 : 1 < (N : ℝ) * r := (div_lt_iff₀ hrPos).mp hN
        have h2 : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ m + 1)
        nlinarith only [h1, h2, hrPos]
      have hShiftMem : (p.1, p.2 + 1 / ((m : ℝ) + 1)) ∈ Ω := hBall (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (div_pos one_pos hmPos), max_eq_right (div_pos one_pos hmPos).le]
        exact hStepLt)
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hShiftMem]
      have hBL := hBiLip p.1 p.2 (p.2 + 1 / ((m : ℝ) + 1)) hp hShiftMem (by linarith [div_pos one_pos hmPos])
      rw [add_sub_cancel_left] at hBL
      have hLo : c_lo ≤ ((m : ℝ) + 1) * (G_inv p - G_inv (p.1, p.2 + 1 / ((m : ℝ) + 1))) := by
        have h1 := mul_le_mul_of_nonneg_left hBL.1 hmPos.le
        have h2 : ((m : ℝ) + 1) * (c_lo * (1 / ((m : ℝ) + 1))) = c_lo := by field_simp [hmPos.ne']
        linarith only [h1, h2]
      have hHi : ((m : ℝ) + 1) * (G_inv p - G_inv (p.1, p.2 + 1 / ((m : ℝ) + 1))) ≤ c_hi := by
        have h1 := mul_le_mul_of_nonneg_left hBL.2 hmPos.le
        have h2 : ((m : ℝ) + 1) * (c_hi * (1 / ((m : ℝ) + 1))) = c_hi := by field_simp [hmPos.ne']
        linarith only [h1, h2]
      exact ⟨ENNReal.ofReal_le_ofReal hLo, ENNReal.ofReal_le_ofReal hHi⟩
    have hLimGe : ENNReal.ofReal c_lo ≤ Filter.limsup (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
        (Ω.indicator G_inv p - Ω.indicator G_inv (p.1, p.2 + 1 / ((m : ℝ) + 1))))) atTop :=
      le_limsup_of_le (by isBoundedDefault) (fun b hb => by
        obtain ⟨m, hm1, hm2⟩ := (hEv.and hb).exists
        exact hm1.1.trans hm2)
    have hLimLe : Filter.limsup (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
        (Ω.indicator G_inv p - Ω.indicator G_inv (p.1, p.2 + 1 / ((m : ℝ) + 1))))) atTop ≤
        ENNReal.ofReal c_hi :=
      limsup_le_of_le (by isBoundedDefault) (hEv.mono fun _ h => h.2)
    dsimp only [g_y, invHeightWeakDy]; rw [neg_neg]
    exact ⟨(ENNReal.toReal_ofReal hclo.le).symm.trans_le (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLimLe) hLimGe),
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLimLe).trans_eq (ENNReal.toReal_ofReal hchiPos.le)⟩
  -- Vertical FTC via `measure_of_lipschitz_antitone_tail` + Vitali differentiation
  have hFTC (t y_a y_b : ℝ) (hyab : y_a < y_b) (hSliceΩ : ∀ y ∈ Icc y_a y_b, (t, y) ∈ Ω)
      (y₁ y₂ : ℝ) (hy₁ : y₁ ∈ Icc y_a y_b) (hy₂ : y₂ ∈ Icc y_a y_b) (hy12 : y₁ ≤ y₂) :
      G_inv (t, y₁) - G_inv (t, y₂) = ∫ y in Ioo y₁ y₂, (-g_y (t, y)) := by
    let M_y : ℝ := G_inv (t, y_a) - G_inv (t, y_b)
    have hMy0 : 0 ≤ M_y := by
      have := (hBiLip t y_a y_b (hSliceΩ y_a ⟨le_rfl, hyab.le⟩) (hSliceΩ y_b ⟨hyab.le, le_rfl⟩) hyab.le).1
      nlinarith only [this, hclo, hyab]
    let R_y : ℝ := max |y_a| |y_b| + 1
    have hRy0 : 0 ≤ R_y := by dsimp only [R_y]; positivity
    let T_y (y : ℝ) : ℝ :=
      if y ≤ y_a then M_y else if y_b ≤ y then 0 else G_inv (t, y) - G_inv (t, y_b)
    have hTyOn (y : ℝ) (hy : y ∈ Icc y_a y_b) : T_y y = G_inv (t, y) - G_inv (t, y_b) := by
      dsimp only [T_y]
      by_cases h1 : y ≤ y_a
      · rw [if_pos h1, le_antisymm h1 hy.1]
      · rw [if_neg h1]
        by_cases h2 : y_b ≤ y
        · rw [if_pos h2, le_antisymm hy.2 h2, sub_self]
        · rw [if_neg h2]
    have hTyEqClamp (y : ℝ) : T_y y = G_inv (t, max y_a (min y y_b)) - G_inv (t, y_b) := by
      dsimp only [T_y]
      by_cases h1 : y ≤ y_a
      · rw [if_pos h1, min_eq_left (h1.trans hyab.le), max_eq_left h1]
      · rw [if_neg h1]
        by_cases h2 : y_b ≤ y
        · rw [if_pos h2, min_eq_right h2, max_eq_right hyab.le, sub_self]
        · rw [if_neg h2, min_eq_left (le_of_not_ge h2), max_eq_right (le_of_not_ge h1)]
    have hTyAnti : Antitone T_y := fun u v huv => by
      rw [hTyEqClamp u, hTyEqClamp v]
      have huM : max y_a (min u y_b) ∈ Icc y_a y_b := ⟨le_max_left _ _, max_le hyab.le (min_le_right _ _)⟩
      have hvM : max y_a (min v y_b) ∈ Icc y_a y_b := ⟨le_max_left _ _, max_le hyab.le (min_le_right _ _)⟩
      have hLe : max y_a (min u y_b) ≤ max y_a (min v y_b) :=
        max_le_max le_rfl (min_le_min huv le_rfl)
      have h1 := (hBiLip t _ _ (hSliceΩ _ huM) (hSliceΩ _ hvM) hLe).1
      nlinarith only [h1, hclo, hLe]
    have hTyLip (u v : ℝ) (huv : u ≤ v) : T_y u - T_y v ≤ c_hi * (v - u) := by
      rw [hTyEqClamp u, hTyEqClamp v]
      have huM : max y_a (min u y_b) ∈ Icc y_a y_b := ⟨le_max_left _ _, max_le hyab.le (min_le_right _ _)⟩
      have hvM : max y_a (min v y_b) ∈ Icc y_a y_b := ⟨le_max_left _ _, max_le hyab.le (min_le_right _ _)⟩
      have hLe : max y_a (min u y_b) ≤ max y_a (min v y_b) :=
        max_le_max le_rfl (min_le_min huv le_rfl)
      have hDiff : max y_a (min v y_b) - max y_a (min u y_b) ≤ v - u := by
        have h1 : min v y_b - min u y_b ≤ v - u := by
          rcases le_total v y_b with hvy | hyv
          · rw [min_eq_left hvy, min_eq_left (huv.trans hvy)]
          · rw [min_eq_right hyv]
            rcases le_total u y_b with huy | hyu
            · rw [min_eq_left huy]; linarith
            · rw [min_eq_right hyu]; linarith
        rcases le_total y_a (min v y_b) with h1' | h1'
        · rw [max_eq_right h1']
          rcases le_total y_a (min u y_b) with h2' | h2'
          · rw [max_eq_right h2']; exact h1
          · rw [max_eq_left h2']; linarith
        · rw [max_eq_left h1', max_eq_left ((min_le_min huv le_rfl).trans h1'), sub_self]
          exact sub_nonneg.mpr huv
      have hBL := (hBiLip t _ _ (hSliceΩ _ huM) (hSliceΩ _ hvM) hLe).2
      have hSubEq : (G_inv (t, max y_a (min u y_b)) - G_inv (t, y_b)) -
          (G_inv (t, max y_a (min v y_b)) - G_inv (t, y_b)) =
          G_inv (t, max y_a (min u y_b)) - G_inv (t, max y_a (min v y_b)) := by ring
      rw [hSubEq]
      exact hBL.trans (mul_le_mul_of_nonneg_left hDiff hchiPos.le)
    have hTyLeft (y : ℝ) (hy : y ≤ -R_y) : T_y y = M_y := by
      dsimp only [T_y]; rw [if_pos]; dsimp only [R_y] at hy
      linarith only [hy, neg_abs_le y_a, le_max_left |y_a| |y_b|]
    have hTyRight (y : ℝ) (hy : R_y ≤ y) : T_y y = 0 := by
      dsimp only [T_y]
      have hGe : y_b ≤ y := by dsimp only [R_y] at hy; linarith only [hy, le_abs_self y_b, le_max_right |y_a| |y_b|]
      rw [if_neg (by linarith only [hGe, hyab]), if_pos hGe]
    obtain ⟨μ_y, w_t, hFin, _, hTailEq, _, hwInt, hμWD, hwBnd⟩ :=
      measure_of_lipschitz_antitone_tail hMy0 hRy0 hchiPos.le hTyAnti hTyLip hTyLeft hTyRight
    -- Identify `w_t y = -g_y (t, y)` for a.e. `y ∈ Ioo y_a y_b` via Vitali differentiation!
    have hAE : ∀ᵐ y ∂volume.restrict (Ioo y_a y_b), w_t y = -g_y (t, y) := by
      have hDiff := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
        hwInt.locallyIntegrable
      filter_upwards [ae_restrict_of_ae hDiff, ae_restrict_mem measurableSet_Ioo] with y hyDiff hyIn
      have hSeqRight : Tendsto (fun m : ℕ => y + 1 / ((m : ℝ) + 1)) atTop (𝓝[>] y) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun m => ?_⟩
        · have hInv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
            simpa only [one_div, Function.comp_def] using! tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [add_zero] using tendsto_const_nhds.add hInv
        · show y < y + 1 / ((m : ℝ) + 1)
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
      have hAvg := (hyDiff.comp (Real.tendsto_Icc_vitaliFamily_right y)).comp hSeqRight
      have hAvgEq (m : ℕ) : (⨍ r in Icc y (y + 1 / ((m : ℝ) + 1)), w_t r ∂volume) =
          ((m : ℝ) + 1) * (T_y y - T_y (y + 1 / ((m : ℝ) + 1))) := by
        have hmPos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hLen : 0 < 1 / ((m : ℝ) + 1) := by positivity
        rw [setAverage_eq, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
          one_div, inv_inv, smul_eq_mul]
        congr 1
        rw [← hTailEq y, ← hTailEq (y + ((m : ℝ) + 1)⁻¹)]
        have hDisj : Disjoint (Ico y (y + ((m : ℝ) + 1)⁻¹)) (Ici (y + ((m : ℝ) + 1)⁻¹)) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
        have hAdd := measureReal_union (μ := μ_y) hDisj measurableSet_Ici
        have hInvPos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
        rw [Ico_union_Ici_eq_Ici (by linarith)] at hAdd
        have hSub : μ_y.real (Ici y) - μ_y.real (Ici (y + ((m : ℝ) + 1)⁻¹)) =
            μ_y.real (Ico y (y + ((m : ℝ) + 1)⁻¹)) := by linarith only [hAdd]
        rw [hSub, measureReal_def, hμWD, withDensity_apply _ measurableSet_Ico,
          ← ofReal_integral_eq_lintegral_ofReal hwInt.integrableOn (ae_of_all _ fun r => (hwBnd r).1),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun r _ => (hwBnd r).1),
          setIntegral_congr_set Ico_ae_eq_Icc]
      have hTend : Tendsto (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
          (T_y y - T_y (y + 1 / ((m : ℝ) + 1))))) atTop (𝓝 (ENNReal.ofReal (w_t y))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hAvg.congr hAvgEq)
      -- Eventually `y + 1/(m+1) ∈ Ioo y_a y_b`, so `T_y y - T_y (y + 1/(m+1))` matches `Ω.indicator G_inv`!
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y_b - y))
      have hEvEq : ∀ᶠ m : ℕ in atTop,
          ENNReal.ofReal (((m : ℝ) + 1) *
            (Ω.indicator G_inv (t, y) - Ω.indicator G_inv (t, y + 1 / ((m : ℝ) + 1)))) =
          ENNReal.ofReal (((m : ℝ) + 1) * (T_y y - T_y (y + 1 / ((m : ℝ) + 1)))) := by
        refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
        have hmPos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hLt : y + 1 / ((m : ℝ) + 1) < y_b := by
          have h1 : 1 < (N : ℝ) * (y_b - y) := (div_lt_iff₀ (sub_pos.mpr hyIn.2)).mp hN
          have h2 : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ m + 1)
          have h3 : 1 / ((m : ℝ) + 1) < y_b - y := by
            rw [div_lt_iff₀ hmPos]; nlinarith only [h1, h2, sub_pos.mpr hyIn.2]
          linarith only [h3]
        have hyM : y ∈ Icc y_a y_b := Ioo_subset_Icc_self hyIn
        have hySM : y + 1 / ((m : ℝ) + 1) ∈ Icc y_a y_b :=
          ⟨by linarith only [hyIn.1, div_pos one_pos hmPos], hLt.le⟩
        rw [Set.indicator_of_mem (hSliceΩ y hyM), Set.indicator_of_mem (hSliceΩ _ hySM),
          hTyOn y hyM, hTyOn _ hySM]
        congr 2; ring
      dsimp only [g_y, invHeightWeakDy]; rw [neg_neg, limsup_congr hEvEq, hTend.limsup_eq,
        ENNReal.toReal_ofReal (hwBnd y).1]
    -- Now compute `G_inv (t, y₁) - G_inv (t, y₂) = μ_y.real (Ico y₁ y₂) = ∫_{Ioo y₁ y₂} w_t = ∫_{Ioo y₁ y₂} (-g_y)`!
    have hSub : G_inv (t, y₁) - G_inv (t, y₂) = μ_y.real (Ico y₁ y₂) := by
      have h1 : G_inv (t, y₁) - G_inv (t, y₂) = T_y y₁ - T_y y₂ := by
        rw [hTyOn y₁ hy₁, hTyOn y₂ hy₂]; ring
      rw [h1, ← hTailEq y₁, ← hTailEq y₂]
      have hDisj : Disjoint (Ico y₁ y₂) (Ici y₂) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
      have hAdd := measureReal_union (μ := μ_y) hDisj measurableSet_Ici
      rw [Ico_union_Ici_eq_Ici hy12] at hAdd
      linarith only [hAdd]
    rw [hSub, measureReal_def, hμWD, withDensity_apply _ measurableSet_Ico,
      ← ofReal_integral_eq_lintegral_ofReal hwInt.integrableOn (ae_of_all _ fun r => (hwBnd r).1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun r _ => (hwBnd r).1),
      setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hSubIoo : Ioo y₁ y₂ ⊆ Ioo y_a y_b := fun y hy => ⟨hy₁.1.trans_lt hy.1, hy.2.trans_le hy₂.2⟩
    exact (ae_restrict_iff' measurableSet_Ioo).mp (ae_restrict_of_ae_restrict_of_subset hSubIoo hAE)
  -- Weak `∂_y G_inv = g_y` on any open box `Ioo t_a t_b ×ˢ Ioo y_a y_b` with closure in `Ω`!
  have hWeakDy (t_a t_b y_a y_b : ℝ) (htab : t_a < t_b) (hyab : y_a < y_b)
      (hBoxΩ : Icc t_a t_b ×ˢ Icc y_a y_b ⊆ Ω)
      (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψComp : HasCompactSupport ψ)
      (hψSub : tsupport ψ ⊆ Ioo t_a t_b ×ˢ Ioo y_a y_b) :
      (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, G_inv p * fderiv ℝ ψ p (0, 1)) := by
    let B := Ioo t_a t_b ×ˢ Ioo y_a y_b
    have hBMeas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
    have hψDyC : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p (0, 1)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hSupp1 : ∀ p ∉ B, g_y p * ψ p = 0 := fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hp (hψSub h'), mul_zero]
    have hSupp2 : ∀ p ∉ B, G_inv p * fderiv ℝ ψ p (0, 1) = 0 := fun p hp => by
      have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (hψSub (tsupport_fderiv_subset ℝ h'))
      simp [h0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp1,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp2]
    have hI1 : Integrable (fun p : ℝ × ℝ => g_y p * ψ p)
        ((volume.restrict (Ioo t_a t_b)).prod (volume.restrict (Ioo y_a y_b))) := by
      haveI : IsFiniteMeasure (volume.restrict (Ioo t_a t_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
      haveI : IsFiniteMeasure (volume.restrict (Ioo y_a y_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
      haveI : IsFiniteMeasure (volume.restrict B) := ⟨by
        rw [Measure.restrict_apply_univ, show B = Ioo t_a t_b ×ˢ Ioo y_a y_b from rfl, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top⟩
      obtain ⟨Mψ, hMψ⟩ := (hψComp.isCompact.image hψ.continuous.norm).bddAbove
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (integrable_const (c_hi * max Mψ 0)).mono' (hgyMeas.mul hψ.continuous.measurable).aestronglyMeasurable ?_
      refine (ae_restrict_mem hBMeas).mono fun p hp => ?_
      have hpΩ : p ∈ Ω := hBoxΩ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      have h1 : |g_y p| ≤ c_hi := by
        rw [abs_le]; exact ⟨by linarith only [(hBnd p hpΩ).2], by linarith only [(hBnd p hpΩ).1, hclo, hchi]⟩
      have h2 : |ψ p| ≤ max Mψ 0 := by
        by_cases hm : p ∈ tsupport ψ
        · exact (hMψ ⟨p, hm, rfl⟩).trans (le_max_left _ 0)
        · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right _ 0
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) hchiPos.le
    have hI2 : Integrable (fun p : ℝ × ℝ => G_inv p * fderiv ℝ ψ p (0, 1))
        ((volume.restrict (Ioo t_a t_b)).prod (volume.restrict (Ioo y_a y_b))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hGCont.mono hBoxΩ).mul hψDyC.continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [show B = Ioo t_a t_b ×ˢ Ioo y_a y_b from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod _ hI1, integral_prod _ hI2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hSliceΩ : ∀ y ∈ Icc y_a y_b, (t, y) ∈ Ω := fun y hy => hBoxΩ ⟨Ioo_subset_Icc_self ht, hy⟩
    have hGyOn (y : ℝ) (hy : y ∈ Ioo y_a y_b) :
        G_inv (t, y) = G_inv (t, y_a) + ∫ r in Ioo y_a y, g_y (t, r) := by
      have h1 := hFTC t y_a y_b hyab hSliceΩ y_a y ⟨le_rfl, hyab.le⟩ (Ioo_subset_Icc_self hy) hy.1.le
      rw [integral_neg] at h1
      linarith only [h1]
    have hEq2 : (∫ y in Ioo y_a y_b, G_inv (t, y) * fderiv ℝ ψ (t, y) (0, 1)) =
        (∫ y in Ioo y_a y_b, G_inv (t, y_a) * fderiv ℝ ψ (t, y) (0, 1)) +
        (∫ y in Ioo y_a y_b, (∫ r in Ioo y_a y, g_y (t, r)) * fderiv ℝ ψ (t, y) (0, 1)) := by
      have hA : IntegrableOn (fun y => G_inv (t, y_a) * fderiv ℝ ψ (t, y) (0, 1)) (Ioo y_a y_b) :=
        ((continuousOn_const.mul (hψDyC.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hB : IntegrableOn (fun y => (∫ r in Ioo y_a y, g_y (t, r)) * fderiv ℝ ψ (t, y) (0, 1)) (Ioo y_a y_b) := by
        have hSub : IntegrableOn (fun y => (G_inv (t, y) - G_inv (t, y_a)) * fderiv ℝ ψ (t, y) (0, 1)) (Ioo y_a y_b) :=
          ((((hGCont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hSliceΩ y hy).sub continuousOn_const).mul
            (hψDyC.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact isCompact_Icc).mono_set
              Ioo_subset_Icc_self
        refine hSub.congr_fun (fun y hy => ?_) measurableSet_Ioo
        dsimp only
        rw [hGyOn y hy]
        ring
      rw [← integral_add hA hB]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => by rw [hGyOn y hy]; ring
    -- First term vanishes by smooth 1D FTC in `y` (`ψ(t, y_a) = ψ(t, y_b) = 0`)
    have hFirst0 : (∫ y in Ioo y_a y_b, G_inv (t, y_a) * fderiv ℝ ψ (t, y) (0, 1)) = 0 := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hyab.le]
      have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y_a) (b := y_b)
        (f := fun y => ψ (t, y)) (f' := fun y => fderiv ℝ ψ (t, y) (0, 1))
        (fun y _ => ((hψ.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))))
        ((hψDyC.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      rw [hF]
      have h1 : ψ (t, y_b) = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl y_b) (hψSub h).2.2
      have h2 : ψ (t, y_a) = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl y_a) (hψSub h).2.1
      rw [h1, h2, sub_self, mul_zero]
    -- Second term = `-∫ r in Ioo y_a y_b, g_y (t, r) * ψ (t, r)` via Fubini on `Ioo y_a y_b ×ˢ Ioo y_a y_b`!
    have hSecEq : (∫ y in Ioo y_a y_b, (∫ r in Ioo y_a y, g_y (t, r)) * fderiv ℝ ψ (t, y) (0, 1)) =
        -(∫ r in Ioo y_a y_b, g_y (t, r) * ψ (t, r)) := by
      have hSwapInt : Integrable (fun yr : ℝ × ℝ => if yr.2 < yr.1 then g_y (t, yr.2) * fderiv ℝ ψ (t, yr.1) (0, 1) else 0)
          ((volume.restrict (Ioo y_a y_b)).prod (volume.restrict (Ioo y_a y_b))) := by
        haveI : IsFiniteMeasure (volume.restrict (Ioo y_a y_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        obtain ⟨Mdy, hMdy⟩ := (hψComp.isCompact.image hψDyC.norm).bddAbove
        have hM : Measurable (fun yr : ℝ × ℝ => if yr.2 < yr.1 then g_y (t, yr.2) * fderiv ℝ ψ (t, yr.1) (0, 1) else 0) :=
          Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
            ((hgyMeas.comp (measurable_const.prodMk measurable_snd)).mul
              (hψDyC.measurable.comp (measurable_const.prodMk measurable_fst))) measurable_const
        refine (integrable_const (c_hi * max Mdy 0)).mono' hM.aestronglyMeasurable ?_
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun yr hyr => ?_
        split_ifs
        · have h1 : |g_y (t, yr.2)| ≤ c_hi := by
            rw [abs_le]; have hb := hBnd (t, yr.2) (hSliceΩ yr.2 (Ioo_subset_Icc_self hyr.2))
            exact ⟨by linarith only [hb.2], by linarith only [hb.1, hclo, hchi]⟩
          have h2 : |fderiv ℝ ψ (t, yr.1) (0, 1)| ≤ max Mdy 0 := by
            by_cases hm : (t, yr.1) ∈ tsupport ψ
            · exact (hMdy ⟨(t, yr.1), hm, rfl⟩).trans (le_max_left _ 0)
            · have h0 : fderiv ℝ ψ (t, yr.1) = 0 :=
                image_eq_zero_of_notMem_tsupport fun h' => hm (tsupport_fderiv_subset ℝ h')
              simp [h0]
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hchiPos.le
        · rw [norm_zero]; exact mul_nonneg hchiPos.le (le_max_right _ 0)
      have hLHS : (∫ y in Ioo y_a y_b, (∫ r in Ioo y_a y, g_y (t, r)) * fderiv ℝ ψ (t, y) (0, 1)) =
          ∫ y in Ioo y_a y_b, ∫ r in Ioo y_a y_b, if r < y then g_y (t, r) * fderiv ℝ ψ (t, y) (0, 1) else 0 := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        rw [← integral_mul_const]
        have hSub : Ioo y_a y ⊆ Ioo y_a y_b := fun r hr => ⟨hr.1, hr.2.trans hy.2⟩
        rw [← Measure.restrict_restrict_of_subset hSub, ← integral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        by_cases hlt : r < y
        · rw [Set.indicator_of_mem (show r ∈ Ioo y_a y from ⟨hr.1, hlt⟩), if_pos hlt]
        · have hNot : r ∉ Ioo y_a y := fun h => hlt h.2
          rw [Set.indicator_of_notMem hNot, if_neg hlt]
      rw [hLHS, integral_integral_swap hSwapInt, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hSub : Ioo r y_b ⊆ Ioo y_a y_b := fun y hy => ⟨hr.1.trans hy.1, hy.2⟩
      have hInner : (∫ y in Ioo y_a y_b, if r < y then g_y (t, r) * fderiv ℝ ψ (t, y) (0, 1) else 0) =
          ∫ y in Ioo r y_b, g_y (t, r) * fderiv ℝ ψ (t, y) (0, 1) := by
        symm; rw [← Measure.restrict_restrict_of_subset hSub, ← integral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        by_cases hlt : r < y
        · rw [Set.indicator_of_mem (show y ∈ Ioo r y_b from ⟨hlt, hy.2⟩), if_pos hlt]
        · have hNot : y ∉ Ioo r y_b := fun h => hlt h.1
          rw [Set.indicator_of_notMem hNot, if_neg hlt]
      rw [hInner, integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr.2.le]
      have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := y_b)
        (f := fun y => ψ (t, y)) (f' := fun y => fderiv ℝ ψ (t, y) (0, 1))
        (fun y _ => ((hψ.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))))
        ((hψDyC.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      rw [hF]
      have h1 : ψ (t, y_b) = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl y_b) (hψSub h).2.2
      rw [h1, zero_sub, mul_neg]
    rw [hEq2, hFirst0, zero_add, hSecEq, neg_neg]
  exact ⟨hgyMeas, hBnd, hFTC, hWeakDy⟩

/-! ### Part 3: Rank-Coordinate Perturbation `ν_ε` — Regularity, Cube Identity, and Kinetic Bound -/

/-- Uniform gradient and Lipschitz bounds for a smooth compactly supported test function `φ`. -/
private lemma smooth_compact_grad_bounds {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ) :
    ∃ M_φ ≥ (0 : ℝ),
      (∀ p : ℝ × ℝ, |φ p| ≤ M_φ ∧ |fderiv ℝ φ p (1, 0)| ≤ M_φ ∧ |fderiv ℝ φ p (0, 1)| ≤ M_φ) ∧
      (∀ p q : ℝ × ℝ, |φ p - φ q| ≤ M_φ * (|p.1 - q.1| + |p.2 - q.2|)) := by
  have hDtC : Continuous (fun p => fderiv ℝ φ p (1, 0)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDyC : Continuous (fun p => fderiv ℝ φ p (0, 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B0, hB0⟩ := (hφComp.isCompact.image hφ.continuous.norm).bddAbove
  obtain ⟨Bt, hBt⟩ := (hφComp.isCompact.image hDtC.norm).bddAbove
  obtain ⟨By, hBy⟩ := (hφComp.isCompact.image hDyC.norm).bddAbove
  let M_φ : ℝ := max (max (max B0 Bt) By) 0
  have hM0 : 0 ≤ M_φ := le_max_right _ _
  have hBnd (p : ℝ × ℝ) : |φ p| ≤ M_φ ∧ |fderiv ℝ φ p (1, 0)| ≤ M_φ ∧ |fderiv ℝ φ p (0, 1)| ≤ M_φ := by
    by_cases hm : p ∈ tsupport φ
    · refine ⟨(hB0 ⟨p, hm, rfl⟩).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
        (hBt ⟨p, hm, rfl⟩).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
        (hBy ⟨p, hm, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · have h0 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hm (tsupport_fderiv_subset ℝ h')
      rw [image_eq_zero_of_notMem_tsupport hm, h0]
      simp [hM0]
  refine ⟨M_φ, hM0, hBnd, fun p q => ?_⟩
  have h1 : |φ (p.1, p.2) - φ (q.1, p.2)| ≤ M_φ * |p.1 - q.1| := by
    have hD (t : ℝ) : HasDerivAt (fun s => φ (s, p.2)) (fderiv ℝ φ (t, p.2) (1, 0)) t :=
      (hφ.differentiable (by simp) (t, p.2)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (C := M_φ)
      (fun t _ => (hD t).differentiableAt)
      (fun t _ => by rw [(hD t).deriv, Real.norm_eq_abs]; exact (hBnd (t, p.2)).2.1)
      convex_univ (mem_univ q.1) (mem_univ p.1)
    simpa only [Real.norm_eq_abs] using hLip
  have h2 : |φ (q.1, p.2) - φ (q.1, q.2)| ≤ M_φ * |p.2 - q.2| := by
    have hD (y : ℝ) : HasDerivAt (fun s => φ (q.1, s)) (fderiv ℝ φ (q.1, y) (0, 1)) y :=
      (hφ.differentiable (by simp) (q.1, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y q.1).prodMk (hasDerivAt_id y))
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (C := M_φ)
      (fun y _ => (hD y).differentiableAt)
      (fun y _ => by rw [(hD y).deriv, Real.norm_eq_abs]; exact (hBnd (q.1, y)).2.2)
      convex_univ (mem_univ q.2) (mem_univ p.2)
    simpa only [Real.norm_eq_abs] using hLip
  have hTri := abs_sub_le (φ p) (φ (q.1, p.2)) (φ q)
  linarith only [hTri, h1, h2]

set_option maxHeartbeats 600000 in
/-- **Rank-Coordinate Perturbation Regularity**:
For any `φ ∈ C^∞_c(Ioo t_a t_b ×ˢ Ioo y_a y_b)` with `Icc t_a t_b ×ˢ Icc y_a y_b ⊆ Ω` and
`|ε| ≤ min 1 (min (1 / (2 * C₀ * (M_φ + 1))) (c_lo / (2 * (M_φ + 1))))`, the pushforward
measure family `ν_ε` is a `TallBridgeRegularLimit L G_end H_end ν_ε` agreeing with `ν`
outside `Ioo t_a t_b` and having uniform density bound `≤ 2 * C₀` on `Icc t_a t_b`. -/
theorem rankPerturbation_regular {L : ℝ} {G_end H_end : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G_end H_end ν)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩSub : Ω ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ)))
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    (hBiLip : ∀ t y₁ y₂ : ℝ, (t, y₁) ∈ Ω → (t, y₂) ∈ Ω → y₁ ≤ y₂ →
      c_lo * (y₂ - y₁) ≤
        invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ∧
      invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ≤
        c_hi * (y₂ - y₁))
    {t_a t_b y_a y_b : ℝ} (htab : t_a < t_b) (hyab : y_a < y_b)
    (hBoxΩ : Icc t_a t_b ×ˢ Icc y_a y_b ⊆ Ω)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ)
    (hφSub : tsupport φ ⊆ Ioo t_a t_b ×ˢ Ioo y_a y_b)
    {M_φ : ℝ} (hMφ0 : 0 ≤ M_φ)
    (hMφBnd : ∀ p : ℝ × ℝ, |φ p| ≤ M_φ ∧ |fderiv ℝ φ p (1, 0)| ≤ M_φ ∧ |fderiv ℝ φ p (0, 1)| ≤ M_φ)
    (hMφLip : ∀ p q : ℝ × ℝ, |φ p - φ q| ≤ M_φ * (|p.1 - q.1| + |p.2 - q.2|))
    {C₀ : ℝ} (hC₀Pos : 0 < C₀)
    (hC₀Dens : ∀ t ∈ Icc t_a t_b, ∃ ρ : ℝ → ℝ, Integrable ρ volume ∧
      ν (clampUnitTime t) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
      ∀ x : ℝ, 0 ≤ ρ x ∧ ρ x ≤ C₀)
    {ε : ℝ} (hε1 : |ε| ≤ 1) (hεC0 : |ε| ≤ 1 / (2 * C₀ * (M_φ + 1))) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
    let G_ε : ℝ → ℝ → ℝ := fun t y => G_inv (t, y) + ε * φ (t, y)
    let ν_ε : UnitTime → Measure ℝ := fun t =>
      if (t : ℝ) ∈ Ioo (0 : ℝ) 1 then Measure.map (G_ε t) (volume.restrict (Ioo 0 M)) else ν t
    TallBridgeRegularLimit L G_end H_end ν_ε ∧
    (∀ t : UnitTime, (t : ℝ) ∉ Ioo t_a t_b → ν_ε t = ν t) ∧
    (∀ t ∈ Icc t_a t_b, ∀ y₁ y₂ : ℝ, y₁ ∈ Ioo 0 M → y₂ ∈ Ioo 0 M → y₁ ≤ y₂ →
      (2 * C₀)⁻¹ * (y₂ - y₁) ≤ G_ε t y₁ - G_ε t y₂) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, AEMeasurable (G_ε t) (volume.restrict (Ioo 0 M))) := by
  intro M G_inv G_ε ν_ε
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  obtain ⟨C_h, hChPos, hHolder⟩ := hReg.holder
  have hTailCont : ContinuousOn (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici p.2))
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := continuousOn_tail_of_regularLimit hL hReg
  have hGCont : ContinuousOn G_inv Ω :=
    continuousOn_invertedHeight_of_biLip hL hReg hΩ hΩSub hclo hchi hBiLip
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    invertedHeight_tail_iff_and_map hM0 hRsPos (hReg.total (clampUnitTime t))
      (hSupp (clampUnitTime t))
      (hTailCont.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩)
  have htaPos : 0 < t_a := (hΩSub (hBoxΩ (show (t_a, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨le_rfl, hyab.le⟩⟩))).1.1
  have htbLt1 : t_b < 1 := (hΩSub (hBoxΩ (show (t_b, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨htab.le, le_rfl⟩, ⟨le_rfl, hyab.le⟩⟩))).1.2
  have hyaPos : 0 < y_a := (hΩSub (hBoxΩ (show (t_a, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨le_rfl, hyab.le⟩⟩))).2.1
  have hybLtM : y_b < M := (hΩSub (hBoxΩ (show (t_a, y_b) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨hyab.le, le_rfl⟩⟩))).2.2
  -- 1. `AEMeasurable (G_ε t)` for every `t ∈ (0, 1)`
  have hGinvMeas (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      AEMeasurable (fun y => G_inv (t, y)) (volume.restrict (Ioo 0 M)) := by
    let g (y : ℝ) : ℝ := if y ∈ Ioo 0 M then G_inv (t, y) else if y ≤ 0 then R_s + 1 else -(R_s + 1)
    have hInvAnti : AntitoneOn (fun y => G_inv (t, y)) (Ioo 0 M) := fun y₁ hy₁ y₂ hy₂ h12 => by
      rw [(hSlice t ht).2.1 _ y₁ hy₁, ((hSlice t ht).1 y₂ hy₂).2]; exact h12
    have hgAnti : Antitone g := fun a b hab => by
      dsimp only [g]
      by_cases ha : a ∈ Ioo 0 M <;> by_cases hb : b ∈ Ioo 0 M
      · rw [if_pos hb, if_pos ha]; exact hInvAnti ha hb hab
      · rw [if_neg hb, if_pos ha]
        by_cases hb0 : b ≤ 0
        · exfalso; linarith only [ha.1, hb0, hab]
        · rw [if_neg hb0]; linarith only [((hSlice t ht).1 a ha).1.1]
      · rw [if_pos hb, if_neg ha]
        by_cases ha0 : a ≤ 0
        · rw [if_pos ha0]; linarith only [((hSlice t ht).1 b hb).1.2]
        · exfalso; exact ha ⟨not_le.mp ha0, lt_of_le_of_lt hab hb.2⟩
      · rw [if_neg hb, if_neg ha]
        by_cases hb0 : b ≤ 0
        · rw [if_pos hb0, if_pos (hab.trans hb0)]
        · rw [if_neg hb0]
          by_cases ha0 : a ≤ 0
          · rw [if_pos ha0]; linarith only [hRsPos]
          · rw [if_neg ha0]
    refine hgAnti.measurable.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    dsimp only [g]; rw [if_pos hy]
  have hGεMeas (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : AEMeasurable (G_ε t) (volume.restrict (Ioo 0 M)) :=
    (hGinvMeas t ht).add
      (continuous_const.mul (hφ.continuous.comp (continuous_const.prodMk continuous_id))).aemeasurable
  -- 2. Agreement outside `Ioo t_a t_b`
  have hEqOut (t : UnitTime) (ht : (t : ℝ) ∉ Ioo t_a t_b) : ν_ε t = ν t := by
    dsimp only [ν_ε]
    split_ifs with htIoo
    · have hc : clampUnitTime (t : ℝ) = t := Subtype.ext (clampUnitTime_eq t.2)
      have hEqG : G_ε (t : ℝ) = invertedHeight (ν t) := funext fun y => by
        dsimp only [G_ε, G_inv]
        rw [hc, image_eq_zero_of_notMem_tsupport fun h => ht (hφSub h).1, mul_zero, add_zero]
      rw [hEqG]
      have hMap := (hSlice (t : ℝ) htIoo).2.2
      rw [hc] at hMap
      exact hMap.symm
    · rfl
  -- 3. Global lower slope bound on `Icc t_a t_b`
  have hSlope (t : ℝ) (ht : t ∈ Icc t_a t_b) (y₁ y₂ : ℝ) (hy₁ : y₁ ∈ Ioo 0 M) (hy₂ : y₂ ∈ Ioo 0 M)
      (hy12 : y₁ ≤ y₂) : (2 * C₀)⁻¹ * (y₂ - y₁) ≤ G_ε t y₁ - G_ε t y₂ := by
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨htaPos.trans_le ht.1, ht.2.trans_lt htbLt1⟩
    obtain ⟨ρt, hρtInt, hρtWD, hρtBnd⟩ := hC₀Dens t ht
    haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    have hTailLip (x₁ x₂ : ℝ) (hx12 : x₁ ≤ x₂) :
        (ν (clampUnitTime t)).real (Ici x₁) - (ν (clampUnitTime t)).real (Ici x₂) ≤ C₀ * (x₂ - x₁) := by
      have hDisj : Disjoint (Ico x₁ x₂) (Ici x₂) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
      have hAdd := measureReal_union (μ := ν (clampUnitTime t)) hDisj measurableSet_Ici
      rw [Ico_union_Ici_eq_Ici hx12] at hAdd
      have hSub : (ν (clampUnitTime t)).real (Ici x₁) - (ν (clampUnitTime t)).real (Ici x₂) =
          (ν (clampUnitTime t)).real (Ico x₁ x₂) := by linarith only [hAdd]
      rw [hSub, measureReal_def, hρtWD, withDensity_apply _ measurableSet_Ico,
        ← ofReal_integral_eq_lintegral_ofReal hρtInt.integrableOn (ae_of_all _ fun x => (hρtBnd x).1),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun x _ => (hρtBnd x).1)]
      calc (∫ x in Ico x₁ x₂, ρt x)
          ≤ ∫ _ in Ico x₁ x₂, C₀ := setIntegral_mono_on hρtInt.integrableOn
            (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico fun x _ => (hρtBnd x).2
        _ = C₀ * (x₂ - x₁) := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hx12, mul_comm]
    have hGinvLe : G_inv (t, y₂) ≤ G_inv (t, y₁) := by
      rw [(hSlice t htIoo).2.1 _ y₁ hy₁, ((hSlice t htIoo).1 y₂ hy₂).2]; exact hy12
    have hBase : y₂ - y₁ ≤ C₀ * (G_inv (t, y₁) - G_inv (t, y₂)) := by
      have h1 := hTailLip (G_inv (t, y₂)) (G_inv (t, y₁)) hGinvLe
      rw [((hSlice t htIoo).1 y₂ hy₂).2, ((hSlice t htIoo).1 y₁ hy₁).2] at h1
      exact h1
    have hBaseInv : C₀⁻¹ * (y₂ - y₁) ≤ G_inv (t, y₁) - G_inv (t, y₂) := by
      rw [inv_mul_le_iff₀ hC₀Pos]; linarith only [hBase]
    have hφDiff : |ε * (φ (t, y₁) - φ (t, y₂))| ≤ (2 * C₀)⁻¹ * (y₂ - y₁) := by
      rw [abs_mul]
      have hL : |φ (t, y₁) - φ (t, y₂)| ≤ M_φ * (y₂ - y₁) := by
        have h1 := hMφLip (t, y₁) (t, y₂)
        dsimp only at h1
        rw [sub_self, abs_zero, zero_add, abs_sub_comm y₁ y₂, abs_of_nonneg (sub_nonneg.mpr hy12)] at h1
        exact h1
      have hCoef : |ε| * M_φ ≤ (2 * C₀)⁻¹ := by
        have h1 : |ε| * M_φ ≤ (1 / (2 * C₀ * (M_φ + 1))) * (M_φ + 1) :=
          mul_le_mul hεC0 (by linarith) hMφ0 (by positivity)
        have h2 : (1 / (2 * C₀ * (M_φ + 1))) * (M_φ + 1) = (2 * C₀)⁻¹ := by
          field_simp [hC₀Pos.ne', (by linarith only [hMφ0] : M_φ + 1 ≠ 0)]
        linarith only [h1, h2]
      calc |ε| * |φ (t, y₁) - φ (t, y₂)| ≤ |ε| * (M_φ * (y₂ - y₁)) :=
            mul_le_mul_of_nonneg_left hL (abs_nonneg _)
        _ = (|ε| * M_φ) * (y₂ - y₁) := by ring
        _ ≤ (2 * C₀)⁻¹ * (y₂ - y₁) := mul_le_mul_of_nonneg_right hCoef (sub_nonneg.mpr hy12)
    have hSplit : G_ε t y₁ - G_ε t y₂ = (G_inv (t, y₁) - G_inv (t, y₂)) + ε * (φ (t, y₁) - φ (t, y₂)) := by
      dsimp only [G_ε]; ring
    have hHalf : C₀⁻¹ * (y₂ - y₁) - (2 * C₀)⁻¹ * (y₂ - y₁) = (2 * C₀)⁻¹ * (y₂ - y₁) := by
      field_simp [hC₀Pos.ne']; ring
    rw [hSplit]
    have hAbs := (abs_le.mp hφDiff).1
    linarith only [hBaseInv, hAbs, hHalf]
  -- 4. Verify the 7 fields of `TallBridgeRegularLimit L G_end H_end ν_ε`
  have hTot (t : UnitTime) : ν_ε t univ = ENNReal.ofReal M := by
    dsimp only [ν_ε]
    split_ifs with htIoo
    · rw [Measure.map_apply_of_aemeasurable (hGεMeas t htIoo) MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    · exact hReg.total t
  have hStart : ν_ε unitTimeZero = tallRankProfileMeasure G_end M := by
    rw [hEqOut unitTimeZero (fun h => not_lt_of_ge htaPos.le h.1), hReg.start]
  have hFinish : ν_ε unitTimeOne = tallRankProfileMeasure H_end M := by
    rw [hEqOut unitTimeOne (fun h => not_lt_of_ge htbLt1.le h.2), hReg.finish]
  have hCompSupp : ∃ R_s' > (0 : ℝ), ∀ t : UnitTime, ν_ε t (Icc (-R_s') R_s')ᶜ = 0 := by
    refine ⟨R_s + M_φ + 1, by linarith only [hRsPos, hMφ0], fun t => ?_⟩
    dsimp only [ν_ε]
    split_ifs with htIoo
    · rw [Measure.map_apply_of_aemeasurable (hGεMeas t htIoo) measurableSet_Icc.compl,
        Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty
      have hR := ((hSlice t htIoo).1 y hy.2).1
      have hφB : |ε * φ (t, y)| ≤ M_φ := by
        rw [abs_mul]; exact (mul_le_mul hε1 (hMφBnd (t, y)).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hIn : G_ε t y ∈ Icc (-(R_s + M_φ + 1)) (R_s + M_φ + 1) := by
        dsimp only [G_ε]; have := abs_le.mp hφB
        exact ⟨by linarith only [hR.1, this.1], by linarith only [hR.2, this.2]⟩
      exact hy.1 hIn
    · refine measure_mono_null (s := (Icc (-(R_s + M_φ + 1)) (R_s + M_φ + 1))ᶜ) (t := (Icc (-R_s) R_s)ᶜ)
        (fun x hx hIn => hx ⟨by linarith only [hIn.1, hMφ0], by linarith only [hIn.2, hMφ0]⟩) (hSupp t)
  have hCont (f : ℝ →ᵇ ℝ) : Continuous fun t : UnitTime => ∫ z, f z ∂ν_ε t := by
    let D (t : UnitTime) : ℝ :=
      if (t : ℝ) ∈ Ioo t_a t_b then ∫ y in Ioo y_a y_b, (f (G_ε t y) - f (G_inv (t, y))) else 0
    have hEqSum (t : UnitTime) : (∫ z, f z ∂ν_ε t) = (∫ z, f z ∂ν t) + D t := by
      by_cases ht : (t : ℝ) ∈ Ioo t_a t_b
      · have htIoo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨htaPos.trans ht.1, ht.2.trans htbLt1⟩
        have hc : clampUnitTime (t : ℝ) = t := Subtype.ext (clampUnitTime_eq t.2)
        have h1 : (∫ z, f z ∂ν_ε t) = ∫ y in Ioo 0 M, f (G_ε t y) := by
          dsimp only [ν_ε]; rw [if_pos htIoo]
          exact integral_map (hGεMeas t htIoo) f.continuous.aestronglyMeasurable
        have h2 : (∫ z, f z ∂ν t) = ∫ y in Ioo 0 M, f (G_inv (t, y)) := by
          have hMap := (hSlice (t : ℝ) htIoo).2.2
          rw [hc] at hMap
          conv_lhs => rw [hMap]
          have hEqMap : invertedHeight (ν t) = fun y => G_inv (t, y) := funext fun y => by dsimp only [G_inv]; rw [hc]
          rw [hEqMap]
          exact integral_map (hGinvMeas t htIoo) f.continuous.aestronglyMeasurable
        have hI1 : IntegrableOn (fun y => f (G_ε t y)) (Ioo 0 M) := by
          haveI : IsFiniteMeasure (volume.restrict (Ioo 0 M)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
          exact (integrable_const ‖f‖).mono' (f.continuous.measurable.comp_aemeasurable (hGεMeas t htIoo)).aestronglyMeasurable
            (Eventually.of_forall fun y => f.norm_coe_le_norm _)
        have hI2 : IntegrableOn (fun y => f (G_inv (t, y))) (Ioo 0 M) := by
          haveI : IsFiniteMeasure (volume.restrict (Ioo 0 M)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
          exact (integrable_const ‖f‖).mono' (f.continuous.measurable.comp_aemeasurable (hGinvMeas t htIoo)).aestronglyMeasurable
            (Eventually.of_forall fun y => f.norm_coe_le_norm _)
        have hDiff : (∫ z, f z ∂ν_ε t) - (∫ z, f z ∂ν t) = ∫ y in Ioo y_a y_b, (f (G_ε t y) - f (G_inv (t, y))) := by
          rw [h1, h2, ← integral_sub hI1 hI2]
          refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo
            (fun y hy => ⟨hyaPos.trans hy.1, hy.2.trans hybLtM⟩) fun y hy => ?_
          have h0 : φ (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h => hy.2 (hφSub h).2
          dsimp only [G_ε]; rw [h0, mul_zero, add_zero, sub_self]
        dsimp only [D]; rw [if_pos ht]; linarith only [hDiff]
      · dsimp only [D]; rw [if_neg ht, add_zero, hEqOut t ht]
    have hEqFun : (fun t : UnitTime => ∫ z, f z ∂ν_ε t) = fun t => (∫ z, f z ∂ν t) + D t := funext hEqSum
    rw [hEqFun]
    refine (hReg.continuous f).add ?_
    -- Continuity of `D` on `UnitTime`
    by_cases hEmp : (tsupport φ).Nonempty
    · have hFstC : IsCompact (Prod.fst '' tsupport φ) := hφComp.isCompact.image continuous_fst
      obtain ⟨t_min, htMinM, htMinLe⟩ := hFstC.exists_isMinOn (hEmp.image _) continuousOn_id
      obtain ⟨t_max, htMaxM, htMaxGe⟩ := hFstC.exists_isMaxOn (hEmp.image _) continuousOn_id
      have htMinGt : t_a < t_min := by rcases htMinM with ⟨p, hp, rfl⟩; exact (hφSub hp).1.1
      have htMaxLt : t_max < t_b := by rcases htMaxM with ⟨p, hp, rfl⟩; exact (hφSub hp).1.2
      rw [continuous_iff_continuousAt]
      intro t₀
      by_cases ht₀ : (t₀ : ℝ) ∈ Ioo t_a t_b
      · have hOpen : IsOpen {t : UnitTime | (t : ℝ) ∈ Ioo t_a t_b} := isOpen_Ioo.preimage continuous_subtype_val
        have hEqLoc : D =ᶠ[𝓝 t₀] fun t : UnitTime => ∫ y in Ioo y_a y_b, (f (G_ε t y) - f (G_inv (t, y))) := by
          filter_upwards [hOpen.mem_nhds ht₀] with t ht
          dsimp only [D]; rw [if_pos ht]
        refine ContinuousAt.congr ?_ hEqLoc.symm
        refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => 2 * ‖f‖) ?_ ?_
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        · filter_upwards [hOpen.mem_nhds ht₀] with t ht
          have hC1 : ContinuousOn (fun y => G_inv (t, y)) (Ioo y_a y_b) :=
            hGCont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
              hBoxΩ ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hy⟩
          have hC2 : ContinuousOn (fun y => G_ε t y) (Ioo y_a y_b) :=
            hC1.add (continuousOn_const.mul (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
          exact ((f.continuous.comp_continuousOn hC2).sub (f.continuous.comp_continuousOn hC1)).aestronglyMeasurable
            measurableSet_Ioo
        · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
          calc ‖f (G_ε t y) - f (G_inv (t, y))‖ ≤ ‖f (G_ε t y)‖ + ‖f (G_inv (t, y))‖ := norm_sub_le _ _
            _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
            _ = 2 * ‖f‖ := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          have hGAt : ContinuousAt (fun t : UnitTime => G_inv (t, y)) t₀ :=
            (hGCont.continuousAt (hΩ.mem_nhds (hBoxΩ ⟨Ioo_subset_Icc_self ht₀, Ioo_subset_Icc_self hy⟩))).comp
              (continuous_subtype_val.prodMk continuous_const).continuousAt
          have hGεAt : ContinuousAt (fun t : UnitTime => G_ε t y) t₀ :=
            hGAt.add (continuousAt_const.mul ((hφ.continuous.comp
              (continuous_subtype_val.prodMk continuous_const)).continuousAt))
          exact (f.continuous.continuousAt.comp hGεAt).sub (f.continuous.continuousAt.comp hGAt)
      · have hOpen : IsOpen {t : UnitTime | (t : ℝ) ∉ Icc t_min t_max} :=
          isClosed_Icc.isOpen_compl.preimage continuous_subtype_val
        have ht₀Out : (t₀ : ℝ) ∉ Icc t_min t_max := fun h => ht₀ ⟨htMinGt.trans_le h.1, h.2.trans_lt htMaxLt⟩
        have hEqLoc : D =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
          filter_upwards [hOpen.mem_nhds ht₀Out] with t htOut
          dsimp only [D]
          split_ifs with htIn
          · refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
            have h0 : φ (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun hMem =>
              htOut ⟨htMinLe ⟨(t, y), hMem, rfl⟩, htMaxGe ⟨(t, y), hMem, rfl⟩⟩
            dsimp only [G_ε]; rw [h0, mul_zero, add_zero, sub_self]
          · rfl
        exact continuousAt_const.congr hEqLoc.symm
    · have hφ0 : ∀ p, φ p = 0 := fun p => image_eq_zero_of_notMem_tsupport (Set.not_nonempty_iff_eq_empty.mp hEmp ▸ notMem_empty p)
      have hD0 : D = fun _ => 0 := funext fun t => by
        dsimp only [D]; split_ifs
        · refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => by dsimp only [G_ε]; rw [hφ0, mul_zero, add_zero, sub_self]
        · rfl
      rw [hD0]; exact continuous_const
  -- 5. `1/3`-Hölder Lévy continuity in time
  have hHold : ∃ C_h' > (0 : ℝ), ∀ s t : UnitTime,
      TallTailApprox (C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ))
        (fun z => (ν_ε s).real (Ici z)) (fun z => (ν_ε t).real (Ici z)) := by
    let δ_end : ℝ := min t_a (1 - t_b)
    have hδEndPos : 0 < δ_end := lt_min htaPos (sub_pos.mpr htbLt1)
    let C_h' : ℝ := max (max C_h (M / (δ_end / 2) ^ (1 / 3 : ℝ))) ((1 + M_φ) * C_h + M_φ) + 1
    have hCh'Pos : 0 < C_h' := by
      dsimp only [C_h']; linarith only [hChPos, le_max_left C_h (M / (δ_end / 2) ^ (1 / 3 : ℝ)),
        le_max_left (max C_h (M / (δ_end / 2) ^ (1 / 3 : ℝ))) ((1 + M_φ) * C_h + M_φ)]
    have hChLe : C_h ≤ C_h' := by
      dsimp only [C_h']; linarith only [le_max_left C_h (M / (δ_end / 2) ^ (1 / 3 : ℝ)),
        le_max_left (max C_h (M / (δ_end / 2) ^ (1 / 3 : ℝ))) ((1 + M_φ) * C_h + M_φ)]
    have hBigLe : M / (δ_end / 2) ^ (1 / 3 : ℝ) ≤ C_h' := by
      dsimp only [C_h']; linarith only [le_max_right C_h (M / (δ_end / 2) ^ (1 / 3 : ℝ)),
        le_max_left (max C_h (M / (δ_end / 2) ^ (1 / 3 : ℝ))) ((1 + M_φ) * C_h + M_φ)]
    have hLipLe : (1 + M_φ) * C_h + M_φ ≤ C_h' := by
      dsimp only [C_h']; linarith only [le_max_right (max C_h (M / (δ_end / 2) ^ (1 / 3 : ℝ))) ((1 + M_φ) * C_h + M_φ)]
    -- Helper: one-sided tail inequality for interior `s, t ∈ (0, 1)`
    have hOneSide (s t : UnitTime) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1)
        (x : ℝ) :
        let η := C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ)
        (ν_ε t).real (Ici (x + η)) - η ≤ (ν_ε s).real (Ici x) := by
      intro η
      let η₀ : ℝ := C_h * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ)
      have hη₀NN : 0 ≤ η₀ := mul_nonneg hChPos.le (Real.rpow_nonneg (abs_nonneg _) _)
      have hAbsLe1 : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith only [t.2.1, s.2.2], by linarith only [t.2.2, s.2.1]⟩
      have hPowGe : |(t : ℝ) - (s : ℝ)| ≤ |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) := by
        rcases eq_or_lt_of_le (abs_nonneg ((t : ℝ) - (s : ℝ))) with h0 | hPos
        · rw [← h0, Real.zero_rpow (by norm_num)]
        · conv_lhs => rw [← Real.rpow_one |(t : ℝ) - (s : ℝ)|]
          exact Real.rpow_le_rpow_of_exponent_ge hPos hAbsLe1 (by norm_num)
      have hηGe : η₀ + M_φ * (|(t : ℝ) - (s : ℝ)| + η₀) ≤ η := by
        have h1 : η₀ + M_φ * (|(t : ℝ) - (s : ℝ)| + η₀) ≤ ((1 + M_φ) * C_h + M_φ) * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) := by
          dsimp only [η₀]; nlinarith only [hPowGe, hMφ0]
        exact h1.trans (mul_le_mul_of_nonneg_right hLipLe (Real.rpow_nonneg (abs_nonneg _) _))
      have hη₀Leη : η₀ ≤ η := (le_add_of_nonneg_right (mul_nonneg hMφ0 (add_nonneg (abs_nonneg _) hη₀NN))).trans hηGe
      let S_t : Set ℝ := G_ε t ⁻¹' Ici (x + η) ∩ Ioo 0 M
      let S_s : Set ℝ := G_ε s ⁻¹' Ici x ∩ Ioo 0 M
      have hMt : (ν_ε t).real (Ici (x + η)) = volume.real S_t := by
        dsimp only [ν_ε]; rw [if_pos ht, measureReal_def,
          Measure.map_apply_of_aemeasurable (hGεMeas t ht) measurableSet_Ici,
          Measure.restrict_apply' measurableSet_Ioo]; rfl
      have hMs : (ν_ε s).real (Ici x) = volume.real S_s := by
        dsimp only [ν_ε]; rw [if_pos hs, measureReal_def,
          Measure.map_apply_of_aemeasurable (hGεMeas s hs) measurableSet_Ici,
          Measure.restrict_apply' measurableSet_Ioo]; rfl
      rw [hMt, hMs]
      have hSubShift : S_t ∩ Ioo η₀ M ⊆ (fun y => y - η₀) ⁻¹' S_s := fun y ⟨hySt, hyIoo⟩ => by
        have hrIoo : y - η₀ ∈ Ioo 0 M := ⟨sub_pos.mpr hyIoo.1, by linarith only [hyIoo.2, hη₀NN]⟩
        have hyIoo0 : y ∈ Ioo 0 M := hySt.2
        -- Prove `G_inv (s, y - η₀) ≥ G_inv (t, y) - η₀` from `hHolder s t`!
        have hGinvShift : G_inv (t, y) - η₀ ≤ G_inv (s, y - η₀) := by
          have hApp := (hHolder s t (G_inv (t, y) - η₀)).1
          rw [sub_add_cancel] at hApp
          have hcs : clampUnitTime (s : ℝ) = s := Subtype.ext (clampUnitTime_eq s.2)
          have hct : clampUnitTime (t : ℝ) = t := Subtype.ext (clampUnitTime_eq t.2)
          have hTy : (ν t).real (Ici (G_inv (t, y))) = y := by
            dsimp only [G_inv]; rw [hct]
            have h1 := ((hSlice t ht).1 y hyIoo0).2; rwa [hct] at h1
          dsimp only at hApp
          rw [hTy] at hApp
          have h2 := ((hSlice s hs).2.1 (G_inv (t, y) - η₀) (y - η₀) hrIoo).mpr
          rw [hcs] at h2
          dsimp only [G_inv]; rw [hcs]; exact h2 hApp
        have hDiffφ : |ε * (φ (s, y - η₀) - φ (t, y))| ≤ M_φ * (|(t : ℝ) - (s : ℝ)| + η₀) := by
          rw [abs_mul]
          have hL := hMφLip (s, y - η₀) (t, y)
          dsimp only at hL
          rw [abs_sub_comm (s : ℝ) (t : ℝ), sub_sub_cancel_left, abs_neg, abs_of_nonneg hη₀NN] at hL
          exact (mul_le_mul hε1 hL (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hGe : x ≤ G_ε s (y - η₀) := by
          have h1 : x + η ≤ G_ε t y := hySt.1
          have hAbs := (abs_le.mp hDiffφ).1
          dsimp only [G_ε] at h1 ⊢
          linarith only [h1, hGinvShift, hAbs, hηGe]
        exact ⟨hGe, hrIoo⟩
      have hCover : S_t ⊆ Ioc 0 η₀ ∪ (S_t ∩ Ioo η₀ M) := fun y hy => by
        by_cases h : y ≤ η₀
        · exact Or.inl ⟨hy.2.1, h⟩
        · exact Or.inr ⟨hy, ⟨lt_of_not_ge h, hy.2.2⟩⟩
      have hStFin : volume S_t ≠ ⊤ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono inter_subset_right)
      have hSsFin : volume S_s ≠ ⊤ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono inter_subset_right)
      have hShiftVol : volume (S_t ∩ Ioo η₀ M) ≤ volume S_s := by
        calc volume (S_t ∩ Ioo η₀ M) ≤ volume ((fun y => y - η₀) ⁻¹' S_s) := measure_mono hSubShift
          _ = volume S_s := (measurePreserving_sub_right (volume : Measure ℝ) η₀).measure_preimage_emb
              (MeasurableEquiv.subRight η₀).measurableEmbedding S_s
      have hReal1 : volume.real S_t ≤ volume.real (Ioc 0 η₀) + volume.real (S_t ∩ Ioo η₀ M) :=
        (measureReal_mono hCover (measure_union_ne_top measure_Ioc_lt_top.ne
          (ne_top_of_le_ne_top hStFin (measure_mono inter_subset_left)))).trans (measureReal_union_le _ _)
      have hReal2 : volume.real (S_t ∩ Ioo η₀ M) ≤ volume.real S_s :=
        ENNReal.toReal_mono hSsFin hShiftVol
      rw [Real.volume_real_Ioc_of_le hη₀NN, sub_zero] at hReal1
      linarith only [hReal1, hReal2, hη₀Leη]
    refine ⟨C_h', hCh'Pos, fun s t => ?_⟩
    by_cases hOut : (s : ℝ) ∉ Ioo t_a t_b ∧ (t : ℝ) ∉ Ioo t_a t_b
    · rw [hEqOut s hOut.1, hEqOut t hOut.2]
      haveI : IsFiniteMeasure (ν t) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
      have hAntiT : Antitone (fun z => (ν t).real (Ici z)) :=
        fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top (ν t) _)
      have hLeη := mul_le_mul_of_nonneg_right hChLe (Real.rpow_nonneg (abs_nonneg ((t : ℝ) - (s : ℝ))) (1 / 3 : ℝ))
      intro z
      have h1 := (hHolder s t z).1
      have h2 := (hHolder s t z).2
      dsimp only at h1 h2 ⊢
      exact ⟨by linarith only [h1, hLeη, hAntiT (show z + C_h * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) ≤ z + C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) by linarith only [hLeη])],
        by linarith only [h2, hLeη, hAntiT (show z - C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) ≤ z - C_h * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) by linarith only [hLeη])]⟩
    · by_cases hFar : δ_end / 2 ≤ |(t : ℝ) - (s : ℝ)|
      · have hηGeM : M ≤ C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) := by
          have hP : (δ_end / 2) ^ (1 / 3 : ℝ) ≤ |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hFar (by norm_num)
          have h1 : (M / (δ_end / 2) ^ (1 / 3 : ℝ)) * (δ_end / 2) ^ (1 / 3 : ℝ) = M :=
            div_mul_cancel₀ M (Real.rpow_pos_of_pos (half_pos hδEndPos) _).ne'
          calc M = (M / (δ_end / 2) ^ (1 / 3 : ℝ)) * (δ_end / 2) ^ (1 / 3 : ℝ) := h1.symm
            _ ≤ C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) :=
              mul_le_mul hBigLe hP (Real.rpow_nonneg (by positivity) _) hCh'Pos.le
        intro z
        have hLeM (u : UnitTime) (w : ℝ) : (ν_ε u).real (Ici w) ≤ M := by
          calc (ν_ε u).real (Ici w) ≤ (ν_ε u).real univ :=
                measureReal_mono (subset_univ _) (by rw [hTot u]; exact ENNReal.ofReal_ne_top)
            _ = M := by rw [measureReal_def, hTot u, ENNReal.toReal_ofReal hM0.le]
        dsimp only
        exact ⟨by linarith only [hLeM t (z + C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ)), hηGeM,
              measureReal_nonneg (μ := ν_ε s) (s := Ici z)],
          by linarith only [hLeM s z, hηGeM,
              measureReal_nonneg (μ := ν_ε t) (s := Ici (z - C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ)))]⟩
      · push_neg at hFar
        have hNear := abs_lt.mp hFar
        have hBothIn : (s : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          rw [not_and_or, not_not, not_not] at hOut
          rcases hOut with hsIn | htIn
          · exact ⟨⟨htaPos.trans hsIn.1, hsIn.2.trans htbLt1⟩,
              ⟨by linarith only [hsIn.1, hNear.1, min_le_left t_a (1 - t_b), hδEndPos],
               by linarith only [hsIn.2, hNear.2, min_le_right t_a (1 - t_b), hδEndPos]⟩⟩
          · exact ⟨⟨by linarith only [htIn.1, hNear.2, min_le_left t_a (1 - t_b), hδEndPos],
               by linarith only [htIn.2, hNear.1, min_le_right t_a (1 - t_b), hδEndPos]⟩,
              ⟨htaPos.trans htIn.1, htIn.2.trans htbLt1⟩⟩
        intro z
        refine ⟨hOneSide s t hBothIn.1 hBothIn.2 z, ?_⟩
        have hSwap := hOneSide t s hBothIn.2 hBothIn.1 (z - C_h' * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ))
        dsimp only at hSwap ⊢
        rw [abs_sub_comm (s : ℝ) (t : ℝ), sub_add_cancel] at hSwap
        linarith only [hSwap]
  -- 6. Uniform interior density bound
  have hIntDens : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C_δ > (0 : ℝ),
      ∀ t : UnitTime, δ ≤ (t : ℝ) → (t : ℝ) ≤ 1 - δ →
        ∃ ρ : ℝ → ℝ, Integrable ρ volume ∧
          ν_ε t = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
          ∀ x : ℝ, 0 ≤ ρ x ∧ ρ x ≤ C_δ := by
    intro δ hδ
    obtain ⟨C_δ, hCδPos, hDens⟩ := hReg.interiorDensity δ hδ
    refine ⟨max C_δ (2 * C₀), lt_of_lt_of_le hCδPos (le_max_left _ _), fun t ht1 ht2 => ?_⟩
    by_cases htIn : (t : ℝ) ∈ Ioo t_a t_b
    · have htIoo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨htaPos.trans htIn.1, htIn.2.trans htbLt1⟩
      haveI : IsFiniteMeasure (ν_ε t) := ⟨by rw [hTot]; exact ENNReal.ofReal_lt_top⟩
      let T_ε (x : ℝ) : ℝ := (ν_ε t).real (Ici x)
      have hTAnti : Antitone T_ε := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
      have hTLip (x₁ x₂ : ℝ) (hx12 : x₁ ≤ x₂) : T_ε x₁ - T_ε x₂ ≤ (2 * C₀) * (x₂ - x₁) := by
        have hDisj : Disjoint (Ico x₁ x₂) (Ici x₂) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
        have hAdd := measureReal_union (μ := ν_ε t) hDisj measurableSet_Ici
        rw [Ico_union_Ici_eq_Ici hx12] at hAdd
        have hSub : T_ε x₁ - T_ε x₂ = (ν_ε t).real (Ico x₁ x₂) := by dsimp only [T_ε]; linarith only [hAdd]
        rw [hSub]
        dsimp only [ν_ε]; rw [if_pos htIoo, measureReal_def,
          Measure.map_apply_of_aemeasurable (hGεMeas t htIoo) measurableSet_Ico,
          Measure.restrict_apply' measurableSet_Ioo]
        let S : Set ℝ := G_ε t ⁻¹' Ico x₁ x₂ ∩ Ioo 0 M
        by_cases hSN : S.Nonempty
        · have hBddB : BddBelow S := ⟨0, fun y hy => hy.2.1.le⟩
          have hSubIcc : S ⊆ Icc (sInf S) (sInf S + (2 * C₀) * (x₂ - x₁)) := fun y hy => by
            refine ⟨csInf_le hBddB hy, ?_⟩
            have hLB : y - (2 * C₀) * (x₂ - x₁) ∈ lowerBounds S := fun z hz => by
              rcases le_total z y with hzy | hyz
              · have hSl := hSlope t (Ioo_subset_Icc_self htIn) z y hz.2 hy.2 hzy
                have hDiff : G_ε t z - G_ε t y ≤ x₂ - x₁ := by linarith only [hz.1.2, hy.1.1]
                have h1 := mul_le_mul_of_nonneg_left (hSl.trans hDiff) (by positivity : (0 : ℝ) ≤ 2 * C₀)
                rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
                linarith only [h1]
              · have : 0 ≤ (2 * C₀) * (x₂ - x₁) := mul_nonneg (by positivity) (sub_nonneg.mpr hx12)
                linarith only [hyz, this]
            have hLeInf := le_csInf hSN hLB
            linarith only [hLeInf]
          calc (volume S).toReal ≤ (volume (Icc (sInf S) (sInf S + (2 * C₀) * (x₂ - x₁)))).toReal :=
                ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hSubIcc)
            _ = (2 * C₀) * (x₂ - x₁) := by
                rw [← measureReal_def, Real.volume_real_Icc_of_le (by nlinarith only [hC₀Pos, hx12]),
                  add_sub_cancel_left]
        · rw [show (G_ε t ⁻¹' Ico x₁ x₂ ∩ Ioo 0 M) = S from rfl, Set.not_nonempty_iff_eq_empty.mp hSN,
            measure_empty, ENNReal.toReal_zero]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr hx12)
      obtain ⟨R_s', hRs'Pos, hSupp'⟩ := hCompSupp
      have hLeft (x : ℝ) (hx : x ≤ -R_s') : T_ε x = M := by
        have hSub : (Ici x)ᶜ ⊆ (Icc (-R_s') R_s')ᶜ := fun z hz hIn => hz (hx.trans hIn.1)
        have h0 : ν_ε t (Ici x)ᶜ = 0 := measure_mono_null hSub (hSupp' t)
        have hAdd := measure_add_measure_compl (s := Ici x) (μ := ν_ε t) measurableSet_Ici
        rw [h0, add_zero, hTot t] at hAdd
        dsimp only [T_ε]; rw [measureReal_def, hAdd, ENNReal.toReal_ofReal hM0.le]
      have hRight (x : ℝ) (hx : R_s' + 1 ≤ x) : T_ε x = 0 := by
        have hSub : Ici x ⊆ (Icc (-R_s') R_s')ᶜ := fun z hz hIn => by linarith only [hx, mem_Ici.mp hz, hIn.2]
        dsimp only [T_ε]; rw [measureReal_def, measure_mono_null hSub (hSupp' t), ENNReal.toReal_zero]
      obtain ⟨μ', ρ', _, hμ'Tot, hμ'Tail, _, hρ'Int, hμ'WD, hρ'Bnd⟩ :=
        measure_of_lipschitz_antitone_tail hM0.le (by linarith only [hRs'Pos] : 0 ≤ R_s' + 1)
          (by positivity : 0 ≤ 2 * C₀) hTAnti hTLip (fun x hx => hLeft x (by linarith)) hRight
      have hEqμ : ν_ε t = μ' :=
        measure_eq_of_tallTailApprox (by rw [hTot]; exact ENNReal.ofReal_ne_top)
          (by rw [hμ'Tot]; exact ENNReal.ofReal_ne_top) fun ε' hε' z => by
            dsimp only
            rw [hμ'Tail, hμ'Tail]
            exact ⟨(sub_le_self _ hε'.le).trans (hTAnti (by linarith)),
              (hTAnti (by linarith)).trans (le_add_of_nonneg_right hε'.le)⟩
      exact ⟨ρ', hρ'Int, hEqμ.trans hμ'WD, fun x => ⟨(hρ'Bnd x).1, (hρ'Bnd x).2.trans (le_max_right _ _)⟩⟩
    · obtain ⟨ρ, hρInt, hρWD, hρBnd⟩ := hDens t ht1 ht2
      exact ⟨ρ, hρInt, (hEqOut t htIn).trans hρWD, fun x => ⟨(hρBnd x).1, (hρBnd x).2.trans (le_max_left _ _)⟩⟩
  exact ⟨⟨hTot, hStart, hFinish, hCont, hCompSupp, hHold, hIntDens⟩, hEqOut, hSlope, hGεMeas⟩

/-- **Single-Slice Zero-Rademacher Cubic Density Formula**:
At a fixed time `t ∈ Icc t_a t_b`, if `G_f : ℝ → ℝ` is continuous and strictly antitone on `Icc y_a y_b`
with `G_f y₁ - G_f y₂ = ∫ y in Ioo y₁ y₂, w y` where `w : ℝ → ℝ` is measurable with `0 < c_w ≤ w ≤ C_w`,
and `μ_t` satisfies `μ_t = volume.withDensity (ofReal ∘ ρ_t)` AND agrees on `Ioo (G_f y_b) (G_f y_a)`
with `Measure.map G_f (volume.restrict (Ioo y_a y_b))`, then:
`∫ x in Ioo (G_f y_b) (G_f y_a), (ρ_t x) ^ 3 = ∫ y in Ioo y_a y_b, (w y)⁻¹ ^ 2`. -/
private lemma slice_cube_eq_inv_slope_sq {y_a y_b c_w C_w : ℝ} (hyab : y_a < y_b)
    (hcw : 0 < c_w) (_hCw : c_w ≤ C_w)
    {G_f w ρ_t : ℝ → ℝ}
    (hGfCont : ContinuousOn G_f (Icc y_a y_b))
    (hwMeas : Measurable w) (hwBnd : ∀ y ∈ Icc y_a y_b, c_w ≤ w y ∧ w y ≤ C_w)
    (hFTC : ∀ y₁ y₂ : ℝ, y₁ ∈ Icc y_a y_b → y₂ ∈ Icc y_a y_b → y₁ ≤ y₂ →
      G_f y₁ - G_f y₂ = ∫ y in Ioo y₁ y₂, w y)
    (hρMeas : Measurable ρ_t) (hρNN : ∀ x, 0 ≤ ρ_t x) (hρBnd : ∃ B ≥ (0 : ℝ), ∀ x, ρ_t x ≤ B)
    (hMapIoo : ∀ x ∈ Ioo (G_f y_b) (G_f y_a),
      (∫ z in Ioo x (G_f y_a), ρ_t z) = (Measure.map G_f (volume.restrict (Ioo y_a y_b))).real (Ici x)) :
    (∫ x in Ioo (G_f y_b) (G_f y_a), (ρ_t x) ^ 3) = ∫ y in Ioo y_a y_b, (w y)⁻¹ ^ 2 := by
  let x_lo : ℝ := G_f y_b
  let x_hi : ℝ := G_f y_a
  have hGfStrict : StrictAntiOn G_f (Icc y_a y_b) := fun y₁ hy₁ y₂ hy₂ hlt => by
    have h1 := hFTC y₁ y₂ hy₁ hy₂ hlt.le
    have hPos : 0 < ∫ y in Ioo y₁ y₂, w y := by
      have hwInt : IntegrableOn w (Ioo y₁ y₂) := by
        haveI : IsFiniteMeasure (volume.restrict (Ioo y₁ y₂)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        refine (integrable_const C_w).mono' hwMeas.aestronglyMeasurable ?_
        refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
        have hyM : y ∈ Icc y_a y_b := ⟨hy₁.1.trans hy.1.le, hy.2.le.trans hy₂.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (hcw.le.trans (hwBnd y hyM).1)]; exact (hwBnd y hyM).2
      have h2 := setIntegral_mono_on (integrableOn_const (C := c_w) (hs := measure_Ioo_lt_top.ne)) hwInt
        measurableSet_Ioo fun y hy => (hwBnd y ⟨hy₁.1.trans hy.1.le, hy.2.le.trans hy₂.2⟩).1
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hlt.le] at h2
      nlinarith only [h2, hcw, hlt]
    linarith only [h1, hPos]
  have hxLt : x_lo < x_hi := hGfStrict ⟨le_rfl, hyab.le⟩ ⟨hyab.le, le_rfl⟩ hyab
  have hGfMeas : AEMeasurable G_f (volume.restrict (Ioo y_a y_b)) :=
    (hGfCont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hGfMeasW : AEMeasurable G_f ((volume.restrict (Ioo y_a y_b)).withDensity (fun y => ENNReal.ofReal (w y))) :=
    hGfMeas.mono_ac (withDensity_absolutelyContinuous _ _)
  -- Step 1: Identify `volume.restrict (Ioo x_lo x_hi) = Measure.map G_f ((volume.restrict (Ioo y_a y_b)).withDensity (ofReal ∘ w))`!
  let μ₁ : Measure ℝ := volume.restrict (Ioo x_lo x_hi)
  let μ_w : Measure ℝ := (volume.restrict (Ioo y_a y_b)).withDensity (fun y => ENNReal.ofReal (w y))
  let μ₂ : Measure ℝ := Measure.map G_f μ_w
  have hwIntIoo : IntegrableOn w (Ioo y_a y_b) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo y_a y_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    refine (integrable_const C_w).mono' hwMeas.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hcw.le.trans (hwBnd y (Ioo_subset_Icc_self hy)).1)]
    exact (hwBnd y (Ioo_subset_Icc_self hy)).2
  have hμwInt (s : Set ℝ) (hs : MeasurableSet s) (hSub : s ⊆ Ioo y_a y_b) :
      μ_w s = ENNReal.ofReal (∫ y in s, w y) := by
    dsimp only [μ_w]
    rw [withDensity_apply _ hs, Measure.restrict_restrict_of_subset hSub,
      ← ofReal_integral_eq_lintegral_ofReal (hwIntIoo.mono_set hSub)
        ((ae_restrict_mem hs).mono fun y hy => hcw.le.trans (hwBnd y (Ioo_subset_Icc_self (hSub hy))).1)]
  have hμwInter (A : Set ℝ) : μ_w A = μ_w (A ∩ Ioo y_a y_b) := by
    have hCompl0 : μ_w (Ioo y_a y_b)ᶜ = 0 := by
      dsimp only [μ_w]
      rw [withDensity_apply _ measurableSet_Ioo.compl, Measure.restrict_restrict measurableSet_Ioo.compl,
        compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc μ_w A ≤ μ_w ((A ∩ Ioo y_a y_b) ∪ (Ioo y_a y_b)ᶜ) :=
          measure_mono fun y hy => by by_cases h : y ∈ Ioo y_a y_b; exact Or.inl ⟨hy, h⟩; exact Or.inr h
      _ ≤ μ_w (A ∩ Ioo y_a y_b) + μ_w (Ioo y_a y_b)ᶜ := measure_union_le _ _
      _ = μ_w (A ∩ Ioo y_a y_b) := by rw [hCompl0, add_zero]
  have hμ₁Tot : μ₁ univ = ENNReal.ofReal (x_hi - x_lo) := by
    dsimp only [μ₁]; rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  have hμ₂Tot : μ₂ univ = ENNReal.ofReal (x_hi - x_lo) := by
    dsimp only [μ₂]; rw [Measure.map_apply_of_aemeasurable hGfMeasW MeasurableSet.univ, preimage_univ,
      hμwInter univ, univ_inter, hμwInt _ measurableSet_Ioo Subset.rfl,
      ← hFTC y_a y_b ⟨le_rfl, hyab.le⟩ ⟨hyab.le, le_rfl⟩ hyab.le]
  have hTailEq (x : ℝ) : μ₁.real (Ici x) = μ₂.real (Ici x) := by
    dsimp only [μ₁, μ₂]
    rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo,
      measureReal_def, Measure.map_apply_of_aemeasurable hGfMeasW measurableSet_Ici,
      hμwInter (G_f ⁻¹' Ici x)]
    by_cases h1 : x ≤ x_lo
    · have hInter1 : Ici x ∩ Ioo x_lo x_hi = Ioo x_lo x_hi := inter_eq_right.mpr fun z hz => h1.trans hz.1.le
      have hInter2 : G_f ⁻¹' Ici x ∩ Ioo y_a y_b = Ioo y_a y_b :=
        inter_eq_right.mpr fun y hy => h1.trans (hGfStrict (Ioo_subset_Icc_self hy) ⟨hyab.le, le_rfl⟩ hy.2).le
      rw [hInter1, Real.volume_Ioo, hInter2, hμwInt _ measurableSet_Ioo Subset.rfl,
        ← hFTC y_a y_b ⟨le_rfl, hyab.le⟩ ⟨hyab.le, le_rfl⟩ hyab.le]
    · by_cases h2 : x_hi ≤ x
      · have hInter1 : Ici x ∩ Ioo x_lo x_hi = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ =>
          not_lt_of_ge (h2.trans hz1) hz2.2
        have hInter2 : G_f ⁻¹' Ici x ∩ Ioo y_a y_b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hy1, hy2⟩ =>
          not_lt_of_ge (h2.trans hy1) (hGfStrict ⟨le_rfl, hyab.le⟩ (Ioo_subset_Icc_self hy2) hy2.1)
        rw [hInter1, hInter2, measure_empty, measure_empty]
      · push_neg at h1 h2
        -- IVT gives unique `y_x ∈ Ioo y_a y_b` with `G_f y_x = x`!
        have hIVT := intermediate_value_Icc' hyab.le hGfCont ⟨h1.le, h2.le⟩
        obtain ⟨y_x, hyxIcc, hyxEq⟩ := hIVT
        have hyxIoo : y_x ∈ Ioo y_a y_b := ⟨lt_of_le_of_ne hyxIcc.1 (fun h => h2.ne (by rw [← hyxEq, ← h])),
          lt_of_le_of_ne hyxIcc.2 (fun h => h1.ne (by rw [← hyxEq, h]))⟩
        have hInter1 : Ici x ∩ Ioo x_lo x_hi = Ico x x_hi := by
          ext z; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
          exact ⟨fun ⟨ha, _, hc⟩ => ⟨ha, hc⟩, fun ⟨ha, hc⟩ => ⟨ha, h1.trans_le ha, hc⟩⟩
        have hPreIoc : G_f ⁻¹' Ici x ∩ Ioo y_a y_b = Ioc y_a y_x := by
          ext y; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioo, mem_Ioc]
          constructor
          · rintro ⟨hxLe, hy⟩
            refine ⟨hy.1, ?_⟩
            by_contra! hGt
            exact not_lt_of_ge hxLe (hyxEq ▸ hGfStrict hyxIcc (Ioo_subset_Icc_self hy) hGt)
          · rintro ⟨hya, hyLe⟩
            have hyIn : y ∈ Icc y_a y_b := ⟨hya.le, hyLe.trans hyxIoo.2.le⟩
            exact ⟨by rcases hyLe.eq_or_lt with rfl | hlt; exact hyxEq.ge; exact (hyxEq ▸ hGfStrict hyIn hyxIcc hlt).le,
              ⟨hya, hyLe.trans_lt hyxIoo.2⟩⟩
        rw [hInter1, Real.volume_Ico, hPreIoc,
          hμwInt _ measurableSet_Ioc (fun y hy => ⟨hy.1, hy.2.trans_lt hyxIoo.2⟩),
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
          ← hFTC y_a y_x ⟨le_rfl, hyab.le⟩ hyxIcc hyxIoo.1.le, hyxEq]
  have hμEq : μ₁ = μ₂ :=
    measure_eq_of_tallTailApprox (by rw [hμ₁Tot]; exact ENNReal.ofReal_ne_top)
      (by rw [hμ₂Tot]; exact ENNReal.ofReal_ne_top) fun ε' hε' z => by
        haveI : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁Tot]; exact ENNReal.ofReal_lt_top⟩
        have hAnti : Antitone (fun w => μ₁.real (Ici w)) :=
          fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
        dsimp only
        rw [← hTailEq, ← hTailEq]
        exact ⟨(sub_le_self _ hε'.le).trans (hAnti (by linarith)),
          (hAnti (by linarith)).trans (le_add_of_nonneg_right hε'.le)⟩
  -- Step 2: Identify `ρ_t (G_f y) * w y = 1` for a.e. `y ∈ Ioo y_a y_b` via Vitali differentiation!
  obtain ⟨B_ρ, hBρ0, hρLeB⟩ := hρBnd
  have hProdInt : IntegrableOn (fun y => ρ_t (G_f y) * w y) (Ioo y_a y_b) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo y_a y_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    refine (integrable_const (B_ρ * C_w)).mono'
      ((hρMeas.comp_aemeasurable hGfMeas).aestronglyMeasurable.mul hwMeas.aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρNN _),
      abs_of_nonneg (hcw.le.trans (hwBnd y (Ioo_subset_Icc_self hy)).1)]
    exact mul_le_mul (hρLeB _) (hwBnd y (Ioo_subset_Icc_self hy)).2 (hcw.le.trans (hwBnd y (Ioo_subset_Icc_self hy)).1) hBρ0
  have hCumEq (y_0 : ℝ) (hy0 : y_0 ∈ Ioo y_a y_b) :
      (∫ y in Ioo y_a y_0, ρ_t (G_f y) * w y) = y_0 - y_a := by
    let x_0 : ℝ := G_f y_0
    have hx0 : x_0 ∈ Ioo x_lo x_hi :=
      ⟨hGfStrict (Ioo_subset_Icc_self hy0) ⟨hyab.le, le_rfl⟩ hy0.2,
       hGfStrict ⟨le_rfl, hyab.le⟩ (Ioo_subset_Icc_self hy0) hy0.1⟩
    have hMap1 : (Measure.map G_f (volume.restrict (Ioo y_a y_b))).real (Ici x_0) = y_0 - y_a := by
      rw [measureReal_def, Measure.map_apply_of_aemeasurable hGfMeas measurableSet_Ici,
        Measure.restrict_apply' measurableSet_Ioo]
      have hSet : G_f ⁻¹' Ici x_0 ∩ Ioo y_a y_b = Ioc y_a y_0 := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨hxLe, hy⟩
          refine ⟨hy.1, ?_⟩
          by_contra! hGt
          exact not_lt_of_ge hxLe (hGfStrict (Ioo_subset_Icc_self hy0) (Ioo_subset_Icc_self hy) hGt)
        · rintro ⟨hya, hyLe⟩
          have hyIn : y ∈ Icc y_a y_b := ⟨hya.le, hyLe.trans hy0.2.le⟩
          exact ⟨by rcases hyLe.eq_or_lt with rfl | hlt; exact le_rfl; exact (hGfStrict hyIn (Ioo_subset_Icc_self hy0) hlt).le,
            ⟨hya, hyLe.trans_lt hy0.2⟩⟩
      rw [hSet, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy0.1.le)]
    have hLHS : (∫ z in Ioo x_0 x_hi, ρ_t z) = ∫ y in Ioo y_a y_0, ρ_t (G_f y) * w y := by
      have hSubX : Ioo x_0 x_hi ⊆ Ioo x_lo x_hi := fun z hz => ⟨hx0.1.trans hz.1, hz.2⟩
      have hIndEq : (∫ z in Ioo x_0 x_hi, ρ_t z) = ∫ z, (Ioo x_0 x_hi).indicator ρ_t z ∂μ₁ := by
        dsimp only [μ₁]; rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hSubX]
      rw [hIndEq, hμEq]
      dsimp only [μ₂]
      rw [integral_map hGfMeasW (hρMeas.indicator measurableSet_Ioo).aestronglyMeasurable]
      rw [integral_withDensity_eq_integral_toReal_smul hwMeas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hSubY : Ioo y_a y_0 ⊆ Ioo y_a y_b := fun y hy => ⟨hy.1, hy.2.trans hy0.2⟩
      symm
      rw [← Measure.restrict_restrict_of_subset hSubY, ← integral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      rw [ENNReal.toReal_ofReal (hcw.le.trans (hwBnd y (Ioo_subset_Icc_self hy)).1), smul_eq_mul, mul_comm]
      by_cases hlt : y < y_0
      · have hInX : G_f y ∈ Ioo x_0 x_hi :=
          ⟨hGfStrict (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hy0) hlt,
           hGfStrict ⟨le_rfl, hyab.le⟩ (Ioo_subset_Icc_self hy) hy.1⟩
        rw [Set.indicator_of_mem (show y ∈ Ioo y_a y_0 from ⟨hy.1, hlt⟩), Set.indicator_of_mem hInX]
      · have hNotX : G_f y ∉ Ioo x_0 x_hi := fun hIn => by
          have hLe : G_f y ≤ G_f y_0 := by
            rcases (le_of_not_gt hlt).eq_or_lt with rfl | hgt
            · exact le_rfl
            · exact (hGfStrict (Ioo_subset_Icc_self hy0) (Ioo_subset_Icc_self hy) hgt).le
          exact not_lt_of_ge hLe hIn.1
        have hNot : y ∉ Ioo y_a y_0 := fun h => hlt h.2
        rw [Set.indicator_of_notMem hNot, Set.indicator_of_notMem hNotX, zero_mul]
    rw [← hLHS, hMapIoo x_0 hx0, hMap1]
  have hAEInv : ∀ᵐ y ∂volume.restrict (Ioo y_a y_b), ρ_t (G_f y) = (w y)⁻¹ := by
    let F_y : ℝ → ℝ := (Ioo y_a y_b).indicator (fun y => ρ_t (G_f y) * w y)
    have hFInt : Integrable F_y volume := hProdInt.integrable_indicator measurableSet_Ioo
    have hDiff := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
      hFInt.locallyIntegrable
    filter_upwards [ae_restrict_of_ae hDiff, ae_restrict_mem measurableSet_Ioo] with y hyDiff hyIn
    have hSeqRight : Tendsto (fun m : ℕ => y + 1 / ((m : ℝ) + 1)) atTop (𝓝[>] y) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have hInv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [one_div, Function.comp_def] using! tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [add_zero] using tendsto_const_nhds.add hInv
      · show y < y + 1 / ((m : ℝ) + 1)
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    have hAvg := (hyDiff.comp (Real.tendsto_Icc_vitaliFamily_right y)).comp hSeqRight
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y_b - y))
    have hEv1 : ∀ᶠ m : ℕ in atTop, (⨍ r in Icc y (y + 1 / ((m : ℝ) + 1)), F_y r ∂volume) = 1 := by
      refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
      have hmPos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hLt : y + 1 / ((m : ℝ) + 1) < y_b := by
        have h1 : 1 < (N : ℝ) * (y_b - y) := (div_lt_iff₀ (sub_pos.mpr hyIn.2)).mp hN
        have h2 : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ m + 1)
        have h3 : 1 / ((m : ℝ) + 1) < y_b - y := by rw [div_lt_iff₀ hmPos]; nlinarith only [h1, h2, sub_pos.mpr hyIn.2]
        linarith only [h3]
      have hSubIoo : Ioo y (y + 1 / ((m : ℝ) + 1)) ⊆ Ioo y_a y_b := fun r hr => ⟨hyIn.1.trans hr.1, hr.2.trans hLt⟩
      have hIntEq : (∫ r in Icc y (y + 1 / ((m : ℝ) + 1)), F_y r) = 1 / ((m : ℝ) + 1) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm,
          setIntegral_congr_fun measurableSet_Ioo fun r hr => Set.indicator_of_mem (hSubIoo hr) _]
        have hUnion : (Ioo y_a (y + 1 / ((m : ℝ) + 1)) : Set ℝ) =ᵐ[volume]
            (Ioo y_a y ∪ Ioo y (y + 1 / ((m : ℝ) + 1)) : Set ℝ) := by
          have h1 : Ioo y_a y ∪ Ioo y (y + 1 / ((m : ℝ) + 1)) = Ioo y_a (y + 1 / ((m : ℝ) + 1)) \ {y} := by
            ext r; simp only [mem_union, mem_Ioo, mem_diff, mem_singleton_iff]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨⟨h1, h2.trans (by linarith [div_pos one_pos hmPos])⟩, h2.ne⟩
              · exact ⟨⟨hyIn.1.trans h1, h2⟩, h1.ne'⟩
            · rintro ⟨⟨h1, h2⟩, hne⟩
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inl ⟨h1, hlt⟩
              · exact Or.inr ⟨hgt, h2⟩
          rw [h1]; exact (diff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton y))).symm
        have hC1 := hCumEq y hyIn
        have hC2 := hCumEq (y + 1 / ((m : ℝ) + 1)) ⟨by linarith [hyIn.1, div_pos one_pos hmPos], hLt⟩
        have hDisj : Disjoint (Ioo y_a y) (Ioo y (y + 1 / ((m : ℝ) + 1))) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2.le h2.1
        have hSubLeft : Ioo y_a y ⊆ Ioo y_a y_b := fun r hr => ⟨hr.1, hr.2.trans hyIn.2⟩
        rw [setIntegral_congr_set hUnion, setIntegral_union hDisj
          measurableSet_Ioo (hProdInt.mono_set hSubLeft) (hProdInt.mono_set hSubIoo)] at hC2
        linarith only [hC1, hC2]
      rw [setAverage_eq, Real.volume_real_Icc_of_le (by linarith [div_pos one_pos hmPos]),
        add_sub_cancel_left, hIntEq, smul_eq_mul, inv_mul_cancel₀ (div_pos one_pos hmPos).ne']
    have hEq1 : F_y y = 1 := tendsto_nhds_unique hAvg (tendsto_const_nhds.congr' (hEv1.mono fun _ h => h.symm))
    dsimp only [F_y] at hEq1; rw [Set.indicator_of_mem hyIn] at hEq1
    exact eq_inv_of_mul_eq_one_left hEq1
  -- Step 3: Push forward `ρ_t ^ 3` along `μ₁ = μ₂`!
  have hCubeEq : (∫ x in Ioo x_lo x_hi, (ρ_t x) ^ 3) = ∫ y in Ioo y_a y_b, (ρ_t (G_f y)) ^ 3 * w y := by
    change (∫ x, (ρ_t x) ^ 3 ∂μ₁) = _
    rw [hμEq]
    dsimp only [μ₂]
    rw [integral_map hGfMeasW (hρMeas.pow_const 3).aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul hwMeas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    rw [ENNReal.toReal_ofReal (hcw.le.trans (hwBnd y (Ioo_subset_Icc_self hy)).1), smul_eq_mul, mul_comm]
  rw [hCubeEq]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hAEInv] with y hy hyIn
  have hwPos : 0 < w y := hcw.trans_le (hwBnd y (Ioo_subset_Icc_self hyIn)).1
  rw [hy hyIn]
  field_simp [hwPos.ne']

set_option maxHeartbeats 1600000 in
/-- **Cubic Density Integrability and Exact Difference Formula for `ν_ε`**:
`ρ_ε ∈ L³((0, 1) × ℝ)` and
`(∫₀¹ ∫ ρ_ε³) - (∫₀¹ ∫ ρ³) = ∫_{B_tx} ((-g_y - ε ∂_y φ)⁻¹ ^ 2 - (-g_y)⁻¹ ^ 2)`. -/
theorem rankPerturbation_cube_diff {L : ℝ} {G_end H_end : ℝ → ℝ} {ν ν_ε : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G_end H_end ν)
    (hRegε : TallBridgeRegularLimit L G_end H_end ν_ε)
    (hCube : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩSub : Ω ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ)))
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    (hBiLip : ∀ t y₁ y₂ : ℝ, (t, y₁) ∈ Ω → (t, y₂) ∈ Ω → y₁ ≤ y₂ →
      c_lo * (y₂ - y₁) ≤
        invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ∧
      invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ≤
        c_hi * (y₂ - y₁))
    {t_a t_b y_a y_b : ℝ} (htab : t_a < t_b) (hyab : y_a < y_b)
    (hBoxΩ : Icc t_a t_b ×ˢ Icc y_a y_b ⊆ Ω)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφSub : tsupport φ ⊆ Ioo t_a t_b ×ˢ Ioo y_a y_b)
    {M_φ C₀ ε : ℝ} (hMφ0 : 0 ≤ M_φ)
    (hMφBnd : ∀ p : ℝ × ℝ, |φ p| ≤ M_φ ∧ |fderiv ℝ φ p (1, 0)| ≤ M_φ ∧ |fderiv ℝ φ p (0, 1)| ≤ M_φ)
    (hC₀Pos : 0 < C₀) (hεClo : |ε| ≤ c_lo / (2 * (M_φ + 1)))
    (hν_εDef : ∀ t : UnitTime, ν_ε t =
      if (t : ℝ) ∈ Ioo (0 : ℝ) 1 then
        Measure.map (fun y => invertedHeight (ν (clampUnitTime t)) y + ε * φ (t, y))
          (volume.restrict (Ioo 0 (L ^ (3 / 2 : ℝ))))
      else ν t)
    (hEqOut : ∀ t : UnitTime, (t : ℝ) ∉ Ioo t_a t_b → ν_ε t = ν t)
    (hSlope : ∀ t ∈ Icc t_a t_b, ∀ y₁ y₂ : ℝ,
      y₁ ∈ Ioo 0 (L ^ (3 / 2 : ℝ)) → y₂ ∈ Ioo 0 (L ^ (3 / 2 : ℝ)) → y₁ ≤ y₂ →
      (2 * C₀)⁻¹ * (y₂ - y₁) ≤
        (invertedHeight (ν (clampUnitTime t)) y₁ + ε * φ (t, y₁)) -
        (invertedHeight (ν (clampUnitTime t)) y₂ + ε * φ (t, y₂)))
    (hGεMeas : ∀ t ∈ Ioo (0 : ℝ) 1,
      AEMeasurable (fun y => invertedHeight (ν (clampUnitTime t)) y + ε * φ (t, y))
        (volume.restrict (Ioo 0 (L ^ (3 / 2 : ℝ))))) :
    let g_y : ℝ × ℝ → ℝ := invHeightWeakDy ν Ω
    let B_tx : Set (ℝ × ℝ) := Icc t_a t_b ×ˢ Icc y_a y_b
    Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν_ε p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
    (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_ε t x) ^ 3) -
      (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν t x) ^ 3) =
      ∫ p in B_tx, ((-g_y p - ε * fderiv ℝ φ p (0, 1))⁻¹ ^ 2 - (-g_y p)⁻¹ ^ 2) := by
  intro g_y B_tx
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
  let G_ε : ℝ → ℝ → ℝ := fun t y => G_inv (t, y) + ε * φ (t, y)
  let ρ := regularLimitDensity ν
  let ρ_ε := regularLimitDensity ν_ε
  obtain ⟨hρM, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, hρBnd, hρWD⟩ := regularLimitDensity_props hL hReg
  obtain ⟨hρεM, hρεNN, ⟨R_ρε, hRρεPos, hρεSupp⟩, hρεBnd, hρεWD⟩ := regularLimitDensity_props hL hRegε
  obtain ⟨hgyMeas, hgyBnd, hgyFTC, _⟩ := invHeightWeakDy_props hL hReg hΩ hΩSub hclo hchi hBiLip
  have hGCont : ContinuousOn G_inv Ω :=
    continuousOn_invertedHeight_of_biLip hL hReg hΩ hΩSub hclo hchi hBiLip
  have htaPos : 0 < t_a := (hΩSub (hBoxΩ (show (t_a, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨le_rfl, hyab.le⟩⟩))).1.1
  have htbLt1 : t_b < 1 := (hΩSub (hBoxΩ (show (t_b, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨htab.le, le_rfl⟩, ⟨le_rfl, hyab.le⟩⟩))).1.2
  have hyaPos : 0 < y_a := (hΩSub (hBoxΩ (show (t_a, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨le_rfl, hyab.le⟩⟩))).2.1
  have hybLtM : y_b < M := (hΩSub (hBoxΩ (show (t_a, y_b) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨hyab.le, le_rfl⟩⟩))).2.2
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  have hTailCont : ContinuousOn (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici p.2))
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := continuousOn_tail_of_regularLimit hL hReg
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    invertedHeight_tail_iff_and_map hM0 hRsPos (hReg.total (clampUnitTime t))
      (hSupp (clampUnitTime t))
      (hTailCont.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩)
  -- Uniform density bound on `Icc t_a t_b` for both `ρ` and `ρ_ε`
  let δ_0 : ℝ := min t_a (1 - t_b) / 2
  have hδ0Mem : δ_0 ∈ Ioo (0 : ℝ) (1 / 2) := by
    dsimp only [δ_0]
    have h1m : 0 < 1 - t_b := sub_pos.mpr htbLt1
    refine ⟨div_pos (lt_min htaPos h1m) two_pos, ?_⟩
    have : min t_a (1 - t_b) ≤ 1 / 2 := by
      rcases le_total t_a (1 - t_b) with h | h
      · rw [min_eq_left h]; linarith only [h, htab]
      · rw [min_eq_right h]; linarith only [h, htab]
    linarith only [this]
  obtain ⟨B_ρε, hBρεPos, hBρε⟩ := hρεBnd δ_0 hδ0Mem
  obtain ⟨B_ρ, hBρPos, hBρ⟩ := hρBnd δ_0 hδ0Mem
  have hTabSubδ0 : Icc t_a t_b ⊆ Icc δ_0 (1 - δ_0) := fun t ht => by
    dsimp only [δ_0]
    exact ⟨by linarith only [ht.1, min_le_left t_a (1 - t_b), htaPos],
      by linarith only [ht.2, min_le_right t_a (1 - t_b), htbLt1]⟩
  -- 1. Agreement `ρ_ε t x = ρ t x` for `t ∉ Ioo t_a t_b`
  have hρEqOutT (t : ℝ) (ht : t ∉ Ioo t_a t_b) (x : ℝ) : ρ_ε t x = ρ t x := by
    dsimp only [ρ_ε, ρ, regularLimitDensity]
    split_ifs with htIoo
    · have htc : (clampUnitTime t : ℝ) = t := clampUnitTime_eq (Ioo_subset_Icc_self htIoo)
      rw [hEqOut (clampUnitTime t) (by rwa [htc])]
    · rfl
  -- 2. Integrability `hCubeε` from `hCube` + boundedness on `Icc t_a t_b ×ˢ Icc (-R_ρε) R_ρε`!
  have hCubeε : Integrable (fun p : ℝ × ℝ => (ρ_ε p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    let S_box : Set (ℝ × ℝ) := Icc t_a t_b ×ˢ Icc (-R_ρε) R_ρε
    have hBoxInt : Integrable (S_box.indicator (fun p : ℝ × ℝ => (ρ_ε p.1 p.2) ^ 3))
        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
      haveI : IsFiniteMeasure (volume.restrict S_box) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
      refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
      unfold IntegrableOn
      rw [Measure.restrict_restrict (measurableSet_Icc.prod measurableSet_Icc)]
      refine ((integrable_const (B_ρε ^ 3)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).mono'
        ((hρεM.pow_const 3).aestronglyMeasurable) ?_
      refine (ae_restrict_mem ((measurableSet_Icc.prod measurableSet_Icc).inter
        (measurableSet_Ioo.prod MeasurableSet.univ))).mono fun p hp => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hρεNN p.1 p.2) 3)]
      exact pow_le_pow_left₀ (hρεNN p.1 p.2) (hBρε p.1 (hTabSubδ0 hp.1.1) p.2) 3
    have hDom : Integrable (fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3 + S_box.indicator (fun p : ℝ × ℝ => (ρ_ε p.1 p.2) ^ 3) p)
        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := hCube.add hBoxInt
    refine hDom.mono' (hρεM.pow_const 3).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hρεNN p.1 p.2) 3)]
    by_cases hpS : p ∈ S_box
    · rw [Set.indicator_of_mem hpS]; linarith only [pow_nonneg (hρNN p.1 p.2) 3]
    · rw [Set.indicator_of_notMem hpS, add_zero]
      by_cases htIn : p.1 ∈ Ioo t_a t_b
      · have hxOut : R_ρε < |p.2| := by
          by_contra! hLe; exact hpS ⟨Ioo_subset_Icc_self htIn, abs_le.mp hLe⟩
        rw [hρεSupp p.1 p.2 (Or.inr hxOut), zero_pow (by norm_num)]
        exact pow_nonneg (hρNN p.1 p.2) 3
      · change (ρ_ε p.1 p.2) ^ 3 ≤ (ρ p.1 p.2) ^ 3
        rw [hρEqOutT p.1 htIn p.2]
  -- 3. At each `t ∈ Icc t_a t_b`, compute `(∫ x, (ρ_ε t x)³) - (∫ x, (ρ t x)³)`!
  have hSliceDiff (t : ℝ) (ht : t ∈ Icc t_a t_b) :
      (∫ x : ℝ, (ρ_ε t x) ^ 3) - (∫ x : ℝ, (ρ t x) ^ 3) =
        ∫ y in Ioo y_a y_b, ((-g_y (t, y) - ε * fderiv ℝ φ (t, y) (0, 1))⁻¹ ^ 2 - (-g_y (t, y))⁻¹ ^ 2) := by
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨htaPos.trans_le ht.1, ht.2.trans_lt htbLt1⟩
    have htc : (clampUnitTime t : ℝ) = t := clampUnitTime_eq (Ioo_subset_Icc_self htIoo)
    let x_lo : ℝ := G_inv (t, y_b)
    let x_hi : ℝ := G_inv (t, y_a)
    have hSliceΩ : ∀ y ∈ Icc y_a y_b, (t, y) ∈ Ω := fun y hy => hBoxΩ ⟨ht, hy⟩
    have hxLt : x_lo < x_hi := by
      have h1 := (hBiLip t y_a y_b (hSliceΩ y_a ⟨le_rfl, hyab.le⟩) (hSliceΩ y_b ⟨hyab.le, le_rfl⟩) hyab.le).1
      nlinarith only [h1, hclo, hyab]
    have hGεEnds : G_ε t y_a = x_hi ∧ G_ε t y_b = x_lo := by
      have h1 : φ (t, y_a) = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl y_a) (hφSub h).2.1
      have h2 : φ (t, y_b) = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl y_b) (hφSub h).2.2
      dsimp only [G_ε, x_hi, x_lo]; rw [h1, h2, mul_zero, add_zero, add_zero]; exact ⟨rfl, rfl⟩
    have hGεOut (y : ℝ) (hy : y ∉ Ioo y_a y_b) : G_ε t y = G_inv (t, y) := by
      dsimp only [G_ε]; rw [image_eq_zero_of_notMem_tsupport fun h => hy (hφSub h).2, mul_zero, add_zero]
    -- Show `ρ_ε t x = ρ t x` for all `x ∉ Ico x_lo x_hi`!
    have hTailOutEq (x : ℝ) (hx : x ≤ x_lo ∨ x_hi ≤ x) :
        (ν_ε (clampUnitTime t)).real (Ici x) = (ν (clampUnitTime t)).real (Ici x) := by
      have hLHS : (ν_ε (clampUnitTime t)).real (Ici x) = volume.real (G_ε t ⁻¹' Ici x ∩ Ioo 0 M) := by
        rw [hν_εDef (clampUnitTime t), if_pos (by rwa [htc])]
        have hEqG : (fun y => invertedHeight (ν (clampUnitTime (clampUnitTime t : ℝ))) y +
            ε * φ ((clampUnitTime t : ℝ), y)) = G_ε t := funext fun y => by rw [htc]
        rw [hEqG, measureReal_def, Measure.map_apply_of_aemeasurable (hGεMeas t htIoo) measurableSet_Ici,
          Measure.restrict_apply' measurableSet_Ioo]; rfl
      have hRHS : (ν (clampUnitTime t)).real (Ici x) = volume.real ((fun y => G_inv (t, y)) ⁻¹' Ici x ∩ Ioo 0 M) := by
        have hMap := (hSlice t htIoo).2.2
        conv_lhs => rw [hMap]
        have hMeas0 : AEMeasurable (fun y => G_inv (t, y)) (volume.restrict (Ioo 0 M)) := by
          have h1 := (hGεMeas t htIoo).sub
            ((continuous_const (y := ε)).mul
              (hφ.continuous.comp ((continuous_const (y := t)).prodMk continuous_id))).aemeasurable
          refine h1.congr (Eventually.of_forall fun y => ?_)
          change (G_inv (t, y) + ε * φ (t, y)) - ε * φ (t, y) = G_inv (t, y)
          exact add_sub_cancel_right _ _
        rw [measureReal_def, Measure.map_apply_of_aemeasurable hMeas0 measurableSet_Ici,
          Measure.restrict_apply' measurableSet_Ioo]; rfl
      rw [hLHS, hRHS]
      have hInvPos : (0 : ℝ) < (2 * C₀)⁻¹ := by positivity
      rcases hx with hLe | hGe
      · have hSetEq : G_ε t ⁻¹' Ici x ∩ Ioo 0 M = (fun y => G_inv (t, y)) ⁻¹' Ici x ∩ Ioo 0 M := by
          ext y; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioo]
          by_cases hyIn : y ∈ Ioo y_a y_b
          · have h1 : x_lo ≤ G_ε t y := by
              have hSl := hSlope t ht y y_b ⟨hyaPos.trans hyIn.1, hyIn.2.trans hybLtM⟩ ⟨hyaPos.trans hyab, hybLtM⟩ hyIn.2.le
              change (2 * C₀)⁻¹ * (y_b - y) ≤ G_ε t y - G_ε t y_b at hSl
              rw [hGεEnds.2] at hSl; nlinarith only [hSl, hInvPos, hyIn.2]
            have h2 : x_lo ≤ G_inv (t, y) := by
              have hBL := (hBiLip t y y_b (hSliceΩ y (Ioo_subset_Icc_self hyIn)) (hSliceΩ y_b ⟨hyab.le, le_rfl⟩) hyIn.2.le).1
              dsimp only [x_lo]; nlinarith only [hBL, hclo, hyIn.2]
            simp [hLe.trans h1, hLe.trans h2]
          · rw [hGεOut y hyIn]
        rw [hSetEq]
      · have hSetEq : G_ε t ⁻¹' Ici x ∩ Ioo 0 M = (fun y => G_inv (t, y)) ⁻¹' Ici x ∩ Ioo 0 M := by
          ext y; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioo]
          by_cases hyIn : y ∈ Ioo y_a y_b
          · have hyMem : y ∈ Ioo 0 M := ⟨hyaPos.trans hyIn.1, hyIn.2.trans hybLtM⟩
            have h1 : G_ε t y < x_hi := by
              have hSl := hSlope t ht y_a y ⟨hyaPos, hyab.trans hybLtM⟩ hyMem hyIn.1.le
              change (2 * C₀)⁻¹ * (y - y_a) ≤ G_ε t y_a - G_ε t y at hSl
              rw [hGεEnds.1] at hSl; nlinarith only [hSl, hInvPos, hyIn.1]
            have h2 : G_inv (t, y) < x_hi := by
              have hBL := (hBiLip t y_a y (hSliceΩ y_a ⟨le_rfl, hyab.le⟩) (hSliceΩ y (Ioo_subset_Icc_self hyIn)) hyIn.1.le).1
              dsimp only [x_hi]; nlinarith only [hBL, hclo, hyIn.1]
            simp [not_le_of_gt (h1.trans_le hGe), not_le_of_gt (h2.trans_le hGe)]
          · rw [hGεOut y hyIn]
        rw [hSetEq]
    have hρEqOutX (x : ℝ) (hx : x < x_lo ∨ x_hi ≤ x) : ρ_ε t x = ρ t x := by
      dsimp only [ρ_ε, ρ, regularLimitDensity]
      rw [if_pos htIoo, if_pos htIoo]
      rcases hx with hLt | hGe
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x_lo - x))
        have hEv : ∀ᶠ m : ℕ in atTop,
            ENNReal.ofReal (((m : ℝ) + 1) * ((ν_ε (clampUnitTime t)).real (Ici x) -
              (ν_ε (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1))))) =
            ENNReal.ofReal (((m : ℝ) + 1) * ((ν (clampUnitTime t)).real (Ici x) -
              (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1))))) := by
          refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
          have hmPos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hStep : x + 1 / ((m : ℝ) + 1) ≤ x_lo := by
            have h1 : 1 < (N : ℝ) * (x_lo - x) := (div_lt_iff₀ (sub_pos.mpr hLt)).mp hN
            have h2 : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ m + 1)
            have h3 : 1 / ((m : ℝ) + 1) < x_lo - x := by rw [div_lt_iff₀ hmPos]; nlinarith only [h1, h2, sub_pos.mpr hLt]
            linarith only [h3]
          rw [hTailOutEq x (Or.inl hLt.le), hTailOutEq _ (Or.inl hStep)]
        rw [limsup_congr hEv]
      · have hEv : ∀ᶠ m : ℕ in atTop,
            ENNReal.ofReal (((m : ℝ) + 1) * ((ν_ε (clampUnitTime t)).real (Ici x) -
              (ν_ε (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1))))) =
            ENNReal.ofReal (((m : ℝ) + 1) * ((ν (clampUnitTime t)).real (Ici x) -
              (ν (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1))))) :=
          Eventually.of_forall fun m => by
            have hPos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            rw [hTailOutEq x (Or.inr hGe), hTailOutEq _ (Or.inr (by linarith only [hGe, hPos]))]
        rw [limsup_congr hEv]
    -- Integrability of `(ρ t)^3` and `(ρ_ε t)^3` on `ℝ` (bounded + compactly supported!)
    have hρ3Int : Integrable (fun x : ℝ => (ρ t x) ^ 3) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Icc (-R_ρ) R_ρ)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have hOn : IntegrableOn (fun x => (ρ t x) ^ 3) (Icc (-R_ρ) R_ρ) :=
        (integrable_const (B_ρ ^ 3)).mono' ((hρM.comp (measurable_const.prodMk measurable_id)).pow_const 3).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hρNN t x) 3)]
            exact pow_le_pow_left₀ (hρNN t x) (hBρ t (hTabSubδ0 ht) x) 3)
      refine ((integrable_indicator_iff measurableSet_Icc).mpr hOn).congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Icc (-R_ρ) R_ρ
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hxOut : R_ρ < |x| := by by_contra! hLe; exact hx (abs_le.mp hLe)
        dsimp only [ρ]; rw [hρSupp t x (Or.inr hxOut), zero_pow (by norm_num)]
    have hρε3Int : Integrable (fun x : ℝ => (ρ_ε t x) ^ 3) volume := by
      haveI : IsFiniteMeasure (volume.restrict (Icc (-R_ρε) R_ρε)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have hOn : IntegrableOn (fun x => (ρ_ε t x) ^ 3) (Icc (-R_ρε) R_ρε) :=
        (integrable_const (B_ρε ^ 3)).mono' ((hρεM.comp (measurable_const.prodMk measurable_id)).pow_const 3).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hρεNN t x) 3)]
            exact pow_le_pow_left₀ (hρεNN t x) (hBρε t (hTabSubδ0 ht) x) 3)
      refine ((integrable_indicator_iff measurableSet_Icc).mpr hOn).congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Icc (-R_ρε) R_ρε
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hxOut : R_ρε < |x| := by by_contra! hLe; exact hx (abs_le.mp hLe)
        dsimp only [ρ_ε]; rw [hρεSupp t x (Or.inr hxOut), zero_pow (by norm_num)]
    -- Collapse `(∫ ρ_ε³) - (∫ ρ³)` to `Ioo x_lo x_hi`!
    have hDiffCollapse : (∫ x : ℝ, (ρ_ε t x) ^ 3) - (∫ x : ℝ, (ρ t x) ^ 3) =
        (∫ x in Ioo x_lo x_hi, (ρ_ε t x) ^ 3) - (∫ x in Ioo x_lo x_hi, (ρ t x) ^ 3) := by
      rw [← integral_sub hρε3Int hρ3Int, ← integral_sub hρε3Int.integrableOn hρ3Int.integrableOn]
      symm
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hNeLo : ∀ᵐ x : ℝ ∂volume, x ≠ x_lo := by
        rw [ae_iff]; exact measure_mono_null (fun x hx => by simpa using hx) (measure_singleton x_lo)
      filter_upwards [hNeLo] with x hxNe
      by_cases hxIn : x ∈ Ioo x_lo x_hi
      · rw [Set.indicator_of_mem hxIn]
      · rw [Set.indicator_of_notMem hxIn]
        have hxOut : x < x_lo ∨ x_hi ≤ x := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hxIn
          rcases hxIn with h1 | h2
          · exact Or.inl (lt_of_le_of_ne h1 hxNe)
          · exact Or.inr h2
        rw [hρEqOutX x hxOut, sub_self]
    rw [hDiffCollapse]
    -- Apply `slice_cube_eq_inv_slope_sq` to BOTH `G_ε t` (with `w_ε`) and `G_inv (t, ·)` (with `-g_y`)!
    let w_0 (y : ℝ) : ℝ := -g_y (t, y)
    let w_ε (y : ℝ) : ℝ := -g_y (t, y) - ε * fderiv ℝ φ (t, y) (0, 1)
    have hεφBnd (y : ℝ) : |ε * fderiv ℝ φ (t, y) (0, 1)| ≤ c_lo / 2 := by
      rw [abs_mul]
      have h1 : |ε| * |fderiv ℝ φ (t, y) (0, 1)| ≤ (c_lo / (2 * (M_φ + 1))) * (M_φ + 1) :=
        mul_le_mul hεClo ((hMφBnd (t, y)).2.2.trans (by linarith)) (abs_nonneg _) (by positivity)
      have h2 : (c_lo / (2 * (M_φ + 1))) * (M_φ + 1) = c_lo / 2 := by
        field_simp [(by linarith only [hMφ0] : M_φ + 1 ≠ 0)]
      linarith only [h1, h2]
    have hw0Bnd (y : ℝ) (hy : y ∈ Icc y_a y_b) : c_lo ≤ w_0 y ∧ w_0 y ≤ c_hi := hgyBnd (t, y) (hSliceΩ y hy)
    have hwεBnd (y : ℝ) (hy : y ∈ Icc y_a y_b) : c_lo / 2 ≤ w_ε y ∧ w_ε y ≤ c_hi + c_lo / 2 := by
      have h1 := hgyBnd (t, y) (hSliceΩ y hy)
      have h2 := abs_le.mp (hεφBnd y)
      dsimp only [w_ε]; exact ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
    have hφDyC : Continuous (fun y => fderiv ℝ φ (t, y) (0, 1)) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_const.prodMk continuous_id)
    have hwεFTC (y₁ y₂ : ℝ) (hy₁ : y₁ ∈ Icc y_a y_b) (hy₂ : y₂ ∈ Icc y_a y_b) (hy12 : y₁ ≤ y₂) :
        G_ε t y₁ - G_ε t y₂ = ∫ y in Ioo y₁ y₂, w_ε y := by
      have h1 := hgyFTC t y_a y_b hyab hSliceΩ y₁ y₂ hy₁ hy₂ hy12
      have h2 : φ (t, y₂) - φ (t, y₁) = ∫ y in Ioo y₁ y₂, fderiv ℝ φ (t, y) (0, 1) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy12]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ => (hφ.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt y
            ((hasDerivAt_const y t).prodMk (hasDerivAt_id y)))
          (hφDyC.intervalIntegrable _ _)).symm
      have hw0I : IntegrableOn w_0 (Ioo y₁ y₂) := by
        haveI : IsFiniteMeasure (volume.restrict (Ioo y₁ y₂)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        refine (integrable_const c_hi).mono' (hgyMeas.comp (measurable_const.prodMk measurable_id)).neg.aestronglyMeasurable ?_
        refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
        have hIn : y ∈ Icc y_a y_b := ⟨hy₁.1.trans hy.1.le, hy.2.le.trans hy₂.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (hclo.le.trans (hw0Bnd y hIn).1)]; exact (hw0Bnd y hIn).2
      have hφI : IntegrableOn (fun y => ε * fderiv ℝ φ (t, y) (0, 1)) (Ioo y₁ y₂) :=
        ((continuous_const.mul hφDyC).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hSub : (∫ y in Ioo y₁ y₂, w_ε y) = (∫ y in Ioo y₁ y₂, w_0 y) - ε * (∫ y in Ioo y₁ y₂, fderiv ℝ φ (t, y) (0, 1)) := by
        rw [← integral_const_mul, ← integral_sub hw0I hφI]
      rw [hSub, ← h1, ← h2]; dsimp only [G_ε]; ring
    -- Verify `hMapIoo` for `ρ_ε t` (and `ρ t`)
    have hMapIooε (x : ℝ) (hx : x ∈ Ioo (G_ε t y_b) (G_ε t y_a)) :
        (∫ z in Ioo x (G_ε t y_a), ρ_ε t z) = (Measure.map (G_ε t) (volume.restrict (Ioo y_a y_b))).real (Ici x) := by
      rw [hGεEnds.1, hGεEnds.2] at hx
      rw [hGεEnds.1]
      have hIntEq : (∫ z in Ioo x x_hi, ρ_ε t z) = (ν_ε (clampUnitTime t)).real (Ioo x x_hi) := by
        rw [measureReal_def, (hρεWD t htIoo).2, withDensity_apply _ measurableSet_Ioo,
          ← ofReal_integral_eq_lintegral_ofReal (hρεWD t htIoo).1.integrableOn (ae_of_all _ fun z => hρεNN t z),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun z _ => hρεNN t z)]
      have hZeroPt : (ν_ε (clampUnitTime t)).real (Ioo x x_hi) = (ν_ε (clampUnitTime t)).real (Ico x x_hi) := by
        rw [measureReal_def, measureReal_def]; congr 1
        have hSing0 : ν_ε (clampUnitTime t) {x} = 0 := by
          rw [(hρεWD t htIoo).2, withDensity_apply _ (measurableSet_singleton x),
            Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]
        have hAE : (Ioo x x_hi : Set ℝ) =ᵐ[ν_ε (clampUnitTime t)] Ico x x_hi := by
          rw [MeasureTheory.ae_eq_set]
          refine ⟨measure_mono_null (fun z hz => absurd ⟨hz.1.1.le, hz.1.2⟩ hz.2) hSing0,
            measure_mono_null (fun z hz => mem_singleton_iff.mpr
              (le_antisymm (by by_contra! h; exact hz.2 ⟨h, hz.1.2⟩) hz.1.1)) hSing0⟩
        exact measure_congr hAE
      rw [hIntEq, hZeroPt]
      rw [hν_εDef (clampUnitTime t), if_pos (by rwa [htc])]
      have hEqG : (fun y => invertedHeight (ν (clampUnitTime (clampUnitTime t : ℝ))) y +
          ε * φ ((clampUnitTime t : ℝ), y)) = G_ε t := funext fun y => by rw [htc]
      rw [hEqG, measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable (hGεMeas t htIoo) measurableSet_Ico,
        Measure.map_apply_of_aemeasurable ((hGεMeas t htIoo).mono_measure
          (Measure.restrict_mono (show Ioo y_a y_b ⊆ Ioo 0 M from
            fun y hy => ⟨hyaPos.trans hy.1, hy.2.trans hybLtM⟩) le_rfl)) measurableSet_Ici,
        Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo]
      congr 1
      have hInvPos : (0 : ℝ) < (2 * C₀)⁻¹ := by positivity
      have hSetEq : G_ε t ⁻¹' Ico x x_hi ∩ Ioo 0 M = G_ε t ⁻¹' Ici x ∩ Ioo y_a y_b := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Ici, mem_Ioo]
        constructor
        · rintro ⟨⟨hxLe, hLtHi⟩, hy0M⟩
          refine ⟨hxLe, ?_, ?_⟩
          · by_contra! hLeA
            have hSl := hSlope t ht y y_a hy0M ⟨hyaPos, hyab.trans hybLtM⟩ hLeA
            change (2 * C₀)⁻¹ * (y_a - y) ≤ G_ε t y - G_ε t y_a at hSl
            rw [hGεEnds.1] at hSl; nlinarith only [hSl, hLtHi, hInvPos, hLeA]
          · by_contra! hGeB
            have hSl := hSlope t ht y_b y ⟨hyaPos.trans hyab, hybLtM⟩ hy0M hGeB
            change (2 * C₀)⁻¹ * (y - y_b) ≤ G_ε t y_b - G_ε t y at hSl
            rw [hGεEnds.2] at hSl; nlinarith only [hSl, hxLe, hx.1, hInvPos, hGeB]
        · rintro ⟨hxLe, hy⟩
          have hy0M : y ∈ Ioo 0 M := ⟨hyaPos.trans hy.1, hy.2.trans hybLtM⟩
          have hSl := hSlope t ht y_a y ⟨hyaPos, hyab.trans hybLtM⟩ hy0M hy.1.le
          change (2 * C₀)⁻¹ * (y - y_a) ≤ G_ε t y_a - G_ε t y at hSl
          rw [hGεEnds.1] at hSl
          exact ⟨⟨hxLe, by nlinarith only [hSl, hInvPos, hy.1]⟩, hy0M⟩
      rw [hSetEq]
    have hMapIoo0 (x : ℝ) (hx : x ∈ Ioo (G_inv (t, y_b)) (G_inv (t, y_a))) :
        (∫ z in Ioo x (G_inv (t, y_a)), ρ t z) =
          (Measure.map (fun y => G_inv (t, y)) (volume.restrict (Ioo y_a y_b))).real (Ici x) := by
      have hIntEq : (∫ z in Ioo x x_hi, ρ t z) = (ν (clampUnitTime t)).real (Ioo x x_hi) := by
        rw [measureReal_def, (hρWD t htIoo).2, withDensity_apply _ measurableSet_Ioo,
          ← ofReal_integral_eq_lintegral_ofReal (hρWD t htIoo).1.integrableOn (ae_of_all _ fun z => hρNN t z),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun z _ => hρNN t z)]
      have hZeroPt : (ν (clampUnitTime t)).real (Ioo x x_hi) = (ν (clampUnitTime t)).real (Ico x x_hi) := by
        rw [measureReal_def, measureReal_def]; congr 1
        have hSing0 : ν (clampUnitTime t) {x} = 0 := by
          rw [(hρWD t htIoo).2, withDensity_apply _ (measurableSet_singleton x),
            Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]
        have hAE : (Ioo x x_hi : Set ℝ) =ᵐ[ν (clampUnitTime t)] Ico x x_hi := by
          rw [MeasureTheory.ae_eq_set]
          refine ⟨measure_mono_null (fun z hz => absurd ⟨hz.1.1.le, hz.1.2⟩ hz.2) hSing0,
            measure_mono_null (fun z hz => mem_singleton_iff.mpr
              (le_antisymm (by by_contra! h; exact hz.2 ⟨h, hz.1.2⟩) hz.1.1)) hSing0⟩
        exact measure_congr hAE
      have hIff := (hSlice t htIoo).2.1
      have hMeas0 : AEMeasurable (fun y => G_inv (t, y)) (volume.restrict (Ioo y_a y_b)) :=
        ((hGCont.mono hBoxΩ).comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
          ⟨ht, Ioo_subset_Icc_self hy⟩).aemeasurable measurableSet_Ioo
      have hDisj : Disjoint (Ico x x_hi) (Ici x_hi) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
      haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
      have hAdd := measureReal_union (μ := ν (clampUnitTime t)) hDisj measurableSet_Ici
      rw [Ico_union_Ici_eq_Ici hx.2.le] at hAdd
      have hLHS2 : (ν (clampUnitTime t)).real (Ico x x_hi) = (ν (clampUnitTime t)).real (Ici x) - y_a := by
        have hyA : (ν (clampUnitTime t)).real (Ici x_hi) = y_a :=
          ((hSlice t htIoo).1 y_a ⟨hyaPos, hyab.trans hybLtM⟩).2
        linarith only [hAdd, hyA]
      have hRHS2 : (Measure.map (fun y => G_inv (t, y)) (volume.restrict (Ioo y_a y_b))).real (Ici x) =
          (ν (clampUnitTime t)).real (Ici x) - y_a := by
        rw [measureReal_def, Measure.map_apply_of_aemeasurable hMeas0 measurableSet_Ici,
          Measure.restrict_apply' measurableSet_Ioo]
        have hTxIn : (ν (clampUnitTime t)).real (Ici x) ∈ Ioo y_a y_b := by
          have h1 : y_a < (ν (clampUnitTime t)).real (Ici x) := by
            by_contra! hLe
            have hAnti : Antitone (fun z => (ν (clampUnitTime t)).real (Ici z)) :=
              fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
            have hEq : (ν (clampUnitTime t)).real (Ici x) = y_a :=
              le_antisymm hLe ((((hSlice t htIoo).1 y_a ⟨hyaPos, hyab.trans hybLtM⟩).2) ▸ hAnti hx.2.le)
            obtain ⟨y', hy'In, hy'Eq⟩ := intermediate_value_Icc' hyab.le
              (hGCont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hSliceΩ y hy) ⟨hx.1.le, hx.2.le⟩
            have hy'Eq' : G_inv (t, y') = x := hy'Eq
            have hy'Gt : y_a < y' := lt_of_le_of_ne hy'In.1 (fun h => hx.2.ne (by rw [← hy'Eq', ← h]))
            have hT' := ((hSlice t htIoo).1 y' ⟨hyaPos.trans hy'Gt, hy'In.2.trans_lt hybLtM⟩).2
            change (ν (clampUnitTime t)).real (Ici (G_inv (t, y'))) = y' at hT'
            rw [hy'Eq'] at hT'; linarith only [hT', hy'Gt, hEq]
          have h2 : (ν (clampUnitTime t)).real (Ici x) < y_b := by
            by_contra! hGe
            exact not_lt_of_ge ((hIff x y_b ⟨hyaPos.trans hyab, hybLtM⟩).mpr hGe) hx.1
          exact ⟨h1, h2⟩
        have hSet : (fun y => G_inv (t, y)) ⁻¹' Ici x ∩ Ioo y_a y_b = Ioc y_a ((ν (clampUnitTime t)).real (Ici x)) := by
          ext y; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioo, mem_Ioc]
          constructor
          · rintro ⟨hxLe, hy⟩
            exact ⟨hy.1, (hIff x y ⟨hyaPos.trans hy.1, hy.2.trans hybLtM⟩).mp hxLe⟩
          · rintro ⟨hya, hyLe⟩
            have hyLtB : y < y_b := hyLe.trans_lt hTxIn.2
            exact ⟨(hIff x y ⟨hyaPos.trans hya, hyLtB.trans hybLtM⟩).mpr hyLe, ⟨hya, hyLtB⟩⟩
        rw [hSet, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hTxIn.1.le)]
      rw [hIntEq, hZeroPt, hLHS2, hRHS2]
    have hCubeSliceε : (∫ x in Ioo x_lo x_hi, (ρ_ε t x) ^ 3) = ∫ y in Ioo y_a y_b, (w_ε y)⁻¹ ^ 2 := by
      rw [← hGεEnds.1, ← hGεEnds.2]
      exact slice_cube_eq_inv_slope_sq hyab (half_pos hclo) (by linarith only [hclo, hchi])
        ((hGCont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hSliceΩ y hy).add
          (continuousOn_const.mul (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn))
        ((hgyMeas.comp (measurable_const.prodMk measurable_id)).neg.sub (measurable_const.mul hφDyC.measurable))
        hwεBnd hwεFTC (hρεM.comp (measurable_const.prodMk measurable_id)) (hρεNN t)
        ⟨B_ρε, hBρεPos.le, hBρε t (hTabSubδ0 ht)⟩ hMapIooε
    have hCubeSlice0 : (∫ x in Ioo x_lo x_hi, (ρ t x) ^ 3) = ∫ y in Ioo y_a y_b, (w_0 y)⁻¹ ^ 2 := by
      have hG0C : ContinuousOn (fun y => G_inv (t, y)) (Icc y_a y_b) :=
        hGCont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hSliceΩ y hy
      have hw0M : Measurable w_0 := (hgyMeas.comp (measurable_const.prodMk measurable_id)).neg
      have hw0FTC : ∀ y₁ y₂ : ℝ, y₁ ∈ Icc y_a y_b → y₂ ∈ Icc y_a y_b → y₁ ≤ y₂ →
          G_inv (t, y₁) - G_inv (t, y₂) = ∫ y in Ioo y₁ y₂, w_0 y :=
        fun y₁ y₂ hy₁ hy₂ hy12 => hgyFTC t y_a y_b hyab hSliceΩ y₁ y₂ hy₁ hy₂ hy12
      exact slice_cube_eq_inv_slope_sq (G_f := fun y => G_inv (t, y)) (w := w_0) (ρ_t := ρ t)
        hyab hclo hchi hG0C hw0M hw0Bnd hw0FTC
        (hρM.comp (measurable_const.prodMk measurable_id)) (hρNN t)
        ⟨B_ρ, hBρPos.le, hBρ t (hTabSubδ0 ht)⟩ hMapIoo0
    rw [hCubeSliceε, hCubeSlice0]
    have hIε : IntegrableOn (fun y => (w_ε y)⁻¹ ^ 2) (Ioo y_a y_b) := by
      haveI : IsFiniteMeasure (volume.restrict (Ioo y_a y_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
      refine (integrable_const ((c_lo / 2)⁻¹ ^ 2)).mono'
        ((((hgyMeas.comp (measurable_const.prodMk measurable_id)).neg.sub (measurable_const.mul hφDyC.measurable)).inv).pow_const 2).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr ((half_pos hclo).le.trans (hwεBnd y (Ioo_subset_Icc_self hy)).1))
        (inv_anti₀ (half_pos hclo) (hwεBnd y (Ioo_subset_Icc_self hy)).1) 2
    have hI0 : IntegrableOn (fun y => (w_0 y)⁻¹ ^ 2) (Ioo y_a y_b) := by
      haveI : IsFiniteMeasure (volume.restrict (Ioo y_a y_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
      refine (integrable_const (c_lo⁻¹ ^ 2)).mono'
        (((hgyMeas.comp (measurable_const.prodMk measurable_id)).neg.inv).pow_const 2).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hclo.le.trans (hw0Bnd y (Ioo_subset_Icc_self hy)).1))
        (inv_anti₀ hclo (hw0Bnd y (Ioo_subset_Icc_self hy)).1) 2
    rw [← integral_sub hIε hI0]
  -- 4. Integrate `hSliceDiff` over `t ∈ (0, 1)`!
  refine ⟨hCubeε, ?_⟩
  have hCubeProd : Integrable (fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hCube
  have hCubeεProd : Integrable (fun p : ℝ × ℝ => (ρ_ε p.1 p.2) ^ 3) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hCubeε
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    ← integral_sub hCubeεProd.integral_prod_left hCubeProd.integral_prod_left]
  have hSubT : Ioo t_a t_b ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨htaPos.trans ht.1, ht.2.trans htbLt1⟩
  have hColT : (∫ t in Ioo (0 : ℝ) 1, ((∫ x : ℝ, (ρ_ε t x) ^ 3) - (∫ x : ℝ, (ρ t x) ^ 3))) =
      ∫ t in Ioo t_a t_b, ((∫ x : ℝ, (ρ_ε t x) ^ 3) - (∫ x : ℝ, (ρ t x) ^ 3)) := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo hSubT fun t ht => ?_
    simp_rw [hρEqOutT t ht.2, sub_self]
  rw [hColT, setIntegral_congr_fun measurableSet_Ioo fun t ht => hSliceDiff t (Ioo_subset_Icc_self ht)]
  -- Convert `∫ t in Ioo t_a t_b, ∫ y in Ioo y_a y_b, ...` to `∫ p in B_tx, ...`!
  have hDiffIntB : Integrable (fun p : ℝ × ℝ => (-g_y p - ε * fderiv ℝ φ p (0, 1))⁻¹ ^ 2 - (-g_y p)⁻¹ ^ 2)
      ((volume.restrict (Ioo t_a t_b)).prod (volume.restrict (Ioo y_a y_b))) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo t_a t_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    haveI : IsFiniteMeasure (volume.restrict (Ioo y_a y_b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have hDyM : Measurable (fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1)) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    have hM : Measurable (fun p : ℝ × ℝ => (-g_y p - ε * fderiv ℝ φ p (0, 1))⁻¹ ^ 2 - (-g_y p)⁻¹ ^ 2) :=
      (((hgyMeas.neg.sub (measurable_const.mul hDyM)).inv).pow_const 2).sub ((hgyMeas.neg.inv).pow_const 2)
    refine (integrable_const ((c_lo / 2)⁻¹ ^ 2 + c_lo⁻¹ ^ 2)).mono' hM.aestronglyMeasurable ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun p hp => ?_
    have h1 := hgyBnd p (hBoxΩ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    have h2 : |ε * fderiv ℝ φ p (0, 1)| ≤ c_lo / 2 := by
      rw [abs_mul]
      have ha : |ε| * |fderiv ℝ φ p (0, 1)| ≤ (c_lo / (2 * (M_φ + 1))) * (M_φ + 1) :=
        mul_le_mul hεClo ((hMφBnd p).2.2.trans (by linarith)) (abs_nonneg _) (by positivity)
      have hb : (c_lo / (2 * (M_φ + 1))) * (M_φ + 1) = c_lo / 2 := by
        field_simp [(by linarith only [hMφ0] : M_φ + 1 ≠ 0)]
      linarith only [ha, hb]
    have hWεGe : c_lo / 2 ≤ -g_y p - ε * fderiv ℝ φ p (0, 1) := by linarith only [h1.1, (abs_le.mp h2).2]
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact add_le_add
      (pow_le_pow_left₀ (inv_nonneg.mpr ((half_pos hclo).le.trans hWεGe)) (inv_anti₀ (half_pos hclo) hWεGe) 2)
      (pow_le_pow_left₀ (inv_nonneg.mpr (hclo.le.trans h1.1)) (inv_anti₀ hclo h1.1) 2)
  rw [← integral_prod _ hDiffIntB, Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine setIntegral_congr_set ?_
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (fun p hp => absurd ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩ hp.2) measure_empty, ?_⟩
  have hSub : (B_tx \ (Ioo t_a t_b ×ˢ Ioo y_a y_b)) ⊆
      ({t_a, t_b} ×ˢ Icc y_a y_b) ∪ (Icc t_a t_b ×ˢ {y_a, y_b}) := by
    rintro ⟨t, y⟩ ⟨⟨⟨ht1, ht2⟩, ⟨hy1, hy2⟩⟩, hNot⟩
    by_cases hta : t = t_a
    · exact Or.inl ⟨Or.inl hta, ⟨hy1, hy2⟩⟩
    by_cases htb : t = t_b
    · exact Or.inl ⟨Or.inr htb, ⟨hy1, hy2⟩⟩
    by_cases hya : y = y_a
    · exact Or.inr ⟨⟨ht1, ht2⟩, Or.inl hya⟩
    by_cases hyb : y = y_b
    · exact Or.inr ⟨⟨ht1, ht2⟩, Or.inr hyb⟩
    exact absurd ⟨⟨lt_of_le_of_ne ht1 (Ne.symm hta), lt_of_le_of_ne ht2 htb⟩,
      ⟨lt_of_le_of_ne hy1 (Ne.symm hya), lt_of_le_of_ne hy2 hyb⟩⟩ hNot
  refine measure_mono_null hSub (measure_union_null ?_ ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    have h0 : volume ({t_a, t_b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    rw [h0, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    have h0 : volume ({y_a, y_b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    rw [h0, mul_zero]

/-- Local Cauchy–Schwarz `L¹ ≤ √(vol) · L²` bound on a finite-measure measurable set. -/
private lemma setIntegral_abs_le_sqrt_mul_sqrt_sq {B : Set (ℝ × ℝ)}
    (hBMeas : MeasurableSet B) (hBFin : volume B < ⊤)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict B)) {δ : ℝ}
    (hSq : (∫ p in B, (f p) ^ 2) ≤ δ) :
    (∫ p in B, |f p|) ≤ Real.sqrt (volume.real B) * Real.sqrt δ := by
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBFin⟩
  have hAbsLp : MemLp (fun p => |f p|) 2 (volume.restrict B) := hf.abs
  have h1Lp : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 (volume.restrict B) := memLp_const 1
  have hCS := abs_real_inner_le_norm (h1Lp.toLp _) (hAbsLp.toLp _)
  have hIn : inner ℝ (h1Lp.toLp _) (hAbsLp.toLp _) = ∫ p in B, |f p| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1Lp.coeFn_toLp, hAbsLp.coeFn_toLp] with p hp1 hp2
    rw [RCLike.inner_apply, conj_trivial, hp1, hp2, mul_one]
  have hN1 : ‖h1Lp.toLp (fun _ => (1 : ℝ))‖ = Real.sqrt (volume.real B) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    have hEq : (∫ p in B, inner ℝ ((h1Lp.toLp (fun _ => (1 : ℝ))) p) ((h1Lp.toLp (fun _ => (1 : ℝ))) p)) =
        ∫ _ in B, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [h1Lp.coeFn_toLp] with p hp
      rw [RCLike.inner_apply, conj_trivial, hp, mul_one]
    rw [hEq, setIntegral_const, smul_eq_mul, mul_one]
  have hN2 : ‖hAbsLp.toLp (fun p => |f p|)‖ ≤ Real.sqrt δ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hEq : (∫ p in B, inner ℝ ((hAbsLp.toLp _) p) ((hAbsLp.toLp _) p)) = ∫ p in B, (f p) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hAbsLp.coeFn_toLp] with p hp
      rw [RCLike.inner_apply, conj_trivial, hp, ← sq, sq_abs]
    rw [hEq]; exact hSq
  rw [hIn, abs_of_nonneg (setIntegral_nonneg hBMeas fun _ _ => abs_nonneg _), hN1] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left hN2 (Real.sqrt_nonneg _))

set_option maxHeartbeats 1200000 in
/-- **Benamou–Brenier Competitor Action Bound for `ν_ε`**:
With `v(p) := u_m (p.1, G_inv p)` from the Riesz velocity `u_m` of `ν`, for every `SmoothCompactTest ψ`:
`benamouBrenierDual ν_ε ψ ≤ K_ν + ε * (∫ p in B_tx, v p * ∂_t φ p) + (ε² / 2) * (∫ p in B_tx, (∂_t φ p)²)`. -/
theorem rankPerturbation_benamouBrenier_bound {L K_ν : ℝ} {G_end H_end : ℝ → ℝ}
    {ν ν_ε : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G_end H_end ν)
    (hRegε : TallBridgeRegularLimit L G_end H_end ν_ε)
    {u_m : ℝ × ℝ → ℝ} (humMeas : Measurable u_m)
    (humMemLp : MemLp u_m 2 (regularLimitWeightedMeasure ν))
    (hKinLe : (1 / 2 : ℝ) * (∫ p : ℝ × ℝ, (u_m p) ^ 2 ∂regularLimitWeightedMeasure ν) ≤ K_ν)
    (hVel : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ →
      (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
      (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) =
        ∫ p : ℝ × ℝ, u_m p * deriv (ψ p.1) p.2 ∂regularLimitWeightedMeasure ν)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩSub : Ω ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ)))
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    (hBiLip : ∀ t y₁ y₂ : ℝ, (t, y₁) ∈ Ω → (t, y₂) ∈ Ω → y₁ ≤ y₂ →
      c_lo * (y₂ - y₁) ≤
        invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ∧
      invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ≤
        c_hi * (y₂ - y₁))
    {t_a t_b y_a y_b : ℝ} (htab : t_a < t_b) (hyab : y_a < y_b)
    (hBoxΩ : Icc t_a t_b ×ˢ Icc y_a y_b ⊆ Ω)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ)
    (hφSub : tsupport φ ⊆ Ioo t_a t_b ×ˢ Ioo y_a y_b)
    {ε : ℝ}
    (hν_εDef : ∀ t : UnitTime, ν_ε t =
      if (t : ℝ) ∈ Ioo (0 : ℝ) 1 then
        Measure.map (fun y => invertedHeight (ν (clampUnitTime t)) y + ε * φ (t, y))
          (volume.restrict (Ioo 0 (L ^ (3 / 2 : ℝ))))
      else ν t)
    (hEqOut : ∀ t : UnitTime, (t : ℝ) ∉ Ioo t_a t_b → ν_ε t = ν t)
    (hGεMeas : ∀ t ∈ Ioo (0 : ℝ) 1,
      AEMeasurable (fun y => invertedHeight (ν (clampUnitTime t)) y + ε * φ (t, y))
        (volume.restrict (Ioo 0 (L ^ (3 / 2 : ℝ)))))
    {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
    let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
    let v : ℝ × ℝ → ℝ := fun p => u_m (p.1, G_inv p)
    let B_tx : Set (ℝ × ℝ) := Icc t_a t_b ×ˢ Icc y_a y_b
    benamouBrenierDual ν_ε ψ ≤
      K_ν + ε * (∫ p in B_tx, v p * fderiv ℝ φ p (1, 0)) +
        (ε ^ 2 / 2) * (∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2) := by
  intro G_inv v B_tx
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  let G_ε : ℝ → ℝ → ℝ := fun t y => G_inv (t, y) + ε * φ (t, y)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, G_inv p)
  let D_dom : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M
  have hDMeas : MeasurableSet D_dom := measurableSet_Ioo.prod measurableSet_Ioo
  have hBtxComp : IsCompact B_tx := isCompact_Icc.prod isCompact_Icc
  have hBtxMeas : MeasurableSet B_tx := measurableSet_Icc.prod measurableSet_Icc
  have htaPos : 0 < t_a := (hΩSub (hBoxΩ (show (t_a, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨le_rfl, hyab.le⟩⟩))).1.1
  have htbLt1 : t_b < 1 := (hΩSub (hBoxΩ (show (t_b, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨htab.le, le_rfl⟩, ⟨le_rfl, hyab.le⟩⟩))).1.2
  have hyaPos : 0 < y_a := (hΩSub (hBoxΩ (show (t_a, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨le_rfl, hyab.le⟩⟩))).2.1
  have hybLtM : y_b < M := (hΩSub (hBoxΩ (show (t_a, y_b) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨hyab.le, le_rfl⟩⟩))).2.2
  have hGCont : ContinuousOn G_inv Ω :=
    continuousOn_invertedHeight_of_biLip hL hReg hΩ hΩSub hclo hchi hBiLip
  obtain ⟨hGinvAEM, hΦAEM, hΦMap⟩ := measurePreserving_invertedHeight hL hReg
  have hvLpDom : MemLp v 2 (volume.restrict D_dom) := by
    have humMap : MemLp u_m 2 (Measure.map Φ (volume.restrict D_dom)) := by
      rwa [hΦMap]
    exact humMap.comp_of_map hΦAEM
  have hvSqEq : (∫ p in D_dom, (v p) ^ 2) = ∫ p : ℝ × ℝ, (u_m p) ^ 2 ∂regularLimitWeightedMeasure ν := by
    rw [← hΦMap, integral_map hΦAEM (humMeas.pow_const 2).aestronglyMeasurable]
  -- Step 1: Choose padded compact box `B_pad ⊆ Ω` strictly containing `B_tx`!
  have hPadEx : ∃ Δ_p > (0 : ℝ), Icc (t_a - Δ_p) (t_b + Δ_p) ×ˢ Icc (y_a - Δ_p) (y_b + Δ_p) ⊆ Ω := by
    have hDistPos : ∀ p ∈ B_tx, ∃ r > (0 : ℝ), Metric.ball p r ⊆ Ω := fun p hp =>
      Metric.isOpen_iff.mp hΩ p (hBoxΩ hp)
    obtain ⟨Δ, hΔPos, hΔ⟩ := hBtxComp.exists_thickening_subset_open hΩ hBoxΩ
    refine ⟨Δ / 2, half_pos hΔPos, fun p hp => hΔ ?_⟩
    rw [Metric.mem_thickening_iff]
    let q : ℝ × ℝ := (max t_a (min p.1 t_b), max y_a (min p.2 y_b))
    refine ⟨q, ⟨⟨le_max_left _ _, max_le htab.le (min_le_right _ _)⟩,
      ⟨le_max_left _ _, max_le hyab.le (min_le_right _ _)⟩⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    have h1 : |p.1 - max t_a (min p.1 t_b)| ≤ Δ / 2 := by
      have hp1 := hp.1
      rcases le_total p.1 t_a with h1 | h1
      · rw [min_eq_left (h1.trans htab.le), max_eq_left h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith only [hp1.1]
      · rcases le_total p.1 t_b with h2 | h2
        · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]; positivity
        · rw [min_eq_right h2, max_eq_right htab.le, abs_of_nonneg (sub_nonneg.mpr h2)]
          linarith only [hp1.2]
    have h2 : |p.2 - max y_a (min p.2 y_b)| ≤ Δ / 2 := by
      have hp2 := hp.2
      rcases le_total p.2 y_a with h1 | h1
      · rw [min_eq_left (h1.trans hyab.le), max_eq_left h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith only [hp2.1]
      · rcases le_total p.2 y_b with h2 | h2
        · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]; positivity
        · rw [min_eq_right h2, max_eq_right hyab.le, abs_of_nonneg (sub_nonneg.mpr h2)]
          linarith only [hp2.2]
    exact ⟨h1.trans_lt (half_lt_self hΔPos), h2.trans_lt (half_lt_self hΔPos)⟩
  obtain ⟨Δ_p, hΔpPos, hBpadΩ⟩ := hPadEx
  let B_pad : Set (ℝ × ℝ) := Icc (t_a - Δ_p) (t_b + Δ_p) ×ˢ Icc (y_a - Δ_p) (y_b + Δ_p)
  have hBpadComp : IsCompact B_pad := isCompact_Icc.prod isCompact_Icc
  have hBpadMeas : MeasurableSet B_pad := measurableSet_Icc.prod measurableSet_Icc
  have hBtxSubPad : B_tx ⊆ B_pad := Set.prod_mono
    (fun t ht => ⟨by linarith only [ht.1, hΔpPos], by linarith only [ht.2, hΔpPos]⟩)
    (fun y hy => ⟨by linarith only [hy.1, hΔpPos], by linarith only [hy.2, hΔpPos]⟩)
  -- Step 2: 2D product-bump mollification of `G₀ := B_pad.indicator G_inv` and `v₀ := B_pad.indicator v`
  let G₀ : ℝ × ℝ → ℝ := B_pad.indicator G_inv
  let v₀ : ℝ × ℝ → ℝ := B_pad.indicator v
  have hG₀Lp : MemLp G₀ 2 volume := by
    refine (memLp_indicator_iff_restrict hBpadMeas.nullMeasurableSet).mpr ?_
    obtain ⟨MG, hMG⟩ := hBpadComp.exists_bound_of_continuousOn (hGCont.mono hBpadΩ)
    haveI : IsFiniteMeasure (volume.restrict B_pad) := ⟨by rw [Measure.restrict_apply_univ]; exact hBpadComp.measure_lt_top⟩
    exact MemLp.of_bound ((hGCont.mono hBpadΩ).aestronglyMeasurable hBpadMeas) (max MG 0)
      ((ae_restrict_mem hBpadMeas).mono fun p hp => (hMG p hp).trans (le_max_left _ 0))
  have hv₀Lp : MemLp v₀ 2 volume :=
    (memLp_indicator_iff_restrict hBpadMeas.nullMeasurableSet).mpr
      (hvLpDom.mono_measure (Measure.restrict_mono (hBpadΩ.trans hΩSub) le_rfl))
  let α_k (k : ℕ) : ContDiffBump (0 : ℝ) :=
    ⟨Δ_p / (4 * ((k + 2 : ℕ) : ℝ)), Δ_p / (2 * ((k + 2 : ℕ) : ℝ)), by positivity,
      by rw [div_lt_div_iff₀ (by positivity) (by positivity)]
         nlinarith only [hΔpPos, (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]⟩
  have hαRad (k : ℕ) : (α_k k).rOut < Δ_p / 2 := by
    change Δ_p / (2 * ((k + 2 : ℕ) : ℝ)) < Δ_p / 2
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
    nlinarith only [hΔpPos, hk]
  have hαTend0 : Tendsto (fun k : ℕ => (α_k k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => Δ_p / (2 * ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0)
    have hEq : (fun k : ℕ => Δ_p / (2 * ((k + 2 : ℕ) : ℝ))) = fun k : ℕ => (Δ_p / 2) / ((k + 2 : ℕ) : ℝ) :=
      funext fun k => by ring
    rw [hEq]; exact (tendsto_const_div_atTop_nhds_zero_nat (Δ_p / 2)).comp (tendsto_add_atTop_nat 2)
  let a_k (k : ℕ) : ℝ → ℝ := (α_k k).normed volume
  let K_k (k : ℕ) (q : ℝ × ℝ) : ℝ := a_k k q.1 * a_k k q.2
  have hKProps (k : ℕ) := prodBump_props (α_k k)
  let G_k (k : ℕ) (t y : ℝ) : ℝ := ∫ q : ℝ × ℝ, K_k k q * G₀ ((t, y) - q)
  let v_k (k : ℕ) (t y : ℝ) : ℝ := ∫ q : ℝ × ℝ, K_k k q * v₀ ((t, y) - q)
  have hGkCont (k : ℕ) : Continuous (fun p : ℝ × ℝ => G_k k p.1 p.2) :=
    (hKProps k).2.1.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hKProps k).1 (hG₀Lp.locallyIntegrable one_le_two)
  have hvkCont (k : ℕ) : Continuous (fun p : ℝ × ℝ => v_k k p.1 p.2) :=
    (hKProps k).2.1.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hKProps k).1 (hv₀Lp.locallyIntegrable one_le_two)
  -- Differentiate `G_k k · y` in `t`: `HasDerivAt (fun r => G_k k r y) (v_k k t y) t` for `(t, y) ∈ B_tx`!
  have hGkDeriv (k : ℕ) (t : ℝ) (ht : t ∈ Icc t_a t_b) (y : ℝ) (hy : y ∈ Icc y_a y_b) :
      HasDerivAt (fun r => G_k k r y) (v_k k t y) t := by
    have haCD : ContDiff ℝ (⊤ : ℕ∞) (a_k k) := (α_k k).contDiff_normed
    have hCov (r : ℝ) : G_k k r y = ∫ q : ℝ × ℝ, K_k k ((r, y) - q) * G₀ q := by
      dsimp only [G_k]
      have h1 := integral_sub_left_eq_self (fun q : ℝ × ℝ => K_k k ((r, y) - q) * G₀ q) volume (r, y)
      simpa only [sub_sub_cancel] using h1
    have hEqFn : (fun r => G_k k r y) = fun r => ∫ q : ℝ × ℝ, a_k k (r - q.1) * a_k k (y - q.2) * G₀ q :=
      funext fun r => by rw [hCov r]; rfl
    rw [hEqFn]
    obtain ⟨Ma, hMa⟩ := (((α_k k).hasCompactSupport_normed (μ := volume)).isCompact.image
      ((α_k k).continuous_normed (μ := volume)).norm).bddAbove
    obtain ⟨Md, hMd⟩ := (((α_k k).hasCompactSupport_normed (μ := volume)).deriv.isCompact.image
      (haCD.continuous_deriv (by simp)).norm).bddAbove
    have hG₀Int : Integrable G₀ volume := by
      haveI : IsFiniteMeasure (volume.restrict B_pad) := ⟨by rw [Measure.restrict_apply_univ]; exact hBpadComp.measure_lt_top⟩
      have hG₀On : IntegrableOn G₀ B_pad := (hG₀Lp.mono_measure Measure.restrict_le_self).integrable one_le_two
      exact (integrable_indicator_iff hBpadMeas).mpr (hG₀On.congr_fun (fun p hp => Set.indicator_of_mem hp _) hBpadMeas)
    have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun r (q : ℝ × ℝ) => a_k k (r - q.1) * a_k k (y - q.2) * G₀ q)
      (F' := fun r (q : ℝ × ℝ) => deriv (a_k k) (r - q.1) * a_k k (y - q.2) * G₀ q)
      (x₀ := t) (bound := fun q => (max Md 0 * max Ma 0) * ‖G₀ q‖)
      (Metric.ball_mem_nhds t (show 0 < Δ_p / 4 by positivity)) ?_ ?_ ?_ ?_ (hG₀Int.norm.const_mul _) ?_
    · -- Identify derivative integral with `v_k k t y` via `weak_dt_invertedHeight_of_velocity`!
      let χ (q : ℝ × ℝ) : ℝ := a_k k (t - q.1) * a_k k (y - q.2)
      have hχCD : ContDiff ℝ (⊤ : ℕ∞) χ :=
        (haCD.comp (contDiff_const.sub contDiff_fst)).mul (haCD.comp (contDiff_const.sub contDiff_snd))
      have hχSubPad : tsupport χ ⊆ B_pad := by
        refine closure_minimal (fun q hq => ?_) (isClosed_Icc.prod isClosed_Icc)
        by_contra hNot
        apply Function.mem_support.mp hq
        have hOut : (α_k k).rOut < ‖(t, y) - q‖ := by
          have hNorm : Δ_p / 2 < ‖(t, y) - q‖ := by
            rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff]
            have hNot' : ¬(q.1 ∈ Icc (t_a - Δ_p) (t_b + Δ_p) ∧ q.2 ∈ Icc (y_a - Δ_p) (y_b + Δ_p)) := hNot
            rw [not_and_or, mem_Icc, mem_Icc, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at hNot'
            rcases hNot' with (h1 | h1) | (h2 | h2)
            · exact Or.inl (by rw [abs_of_pos (by linarith only [ht.1, h1, hΔpPos])]; linarith only [ht.1, h1, hΔpPos])
            · exact Or.inl (by rw [abs_sub_comm, abs_of_pos (by linarith only [ht.2, h1, hΔpPos])]; linarith only [ht.2, h1, hΔpPos])
            · exact Or.inr (by rw [abs_of_pos (by linarith only [hy.1, h2, hΔpPos])]; linarith only [hy.1, h2, hΔpPos])
            · exact Or.inr (by rw [abs_sub_comm, abs_of_pos (by linarith only [hy.2, h2, hΔpPos])]; linarith only [hy.2, h2, hΔpPos])
          exact (hαRad k).trans hNorm
        exact (hKProps k).2.2.2.2.2 ((t, y) - q) hOut
      have hχComp : HasCompactSupport χ := hBpadComp.of_isClosed_subset (isClosed_tsupport χ) hχSubPad
      have hχFderiv (q : ℝ × ℝ) : fderiv ℝ χ q (1, 0) = -deriv (a_k k) (t - q.1) * a_k k (y - q.2) := by
        have hD1 : HasDerivAt (fun s => χ (s, q.2)) (-deriv (a_k k) (t - q.1) * a_k k (y - q.2)) q.1 := by
          have hInner : HasDerivAt (fun s => a_k k (t - s)) (deriv (a_k k) (t - q.1) * (-1)) q.1 :=
            ((haCD.differentiable (by simp) (t - q.1)).hasDerivAt).comp q.1
              ((hasDerivAt_const q.1 t).sub (hasDerivAt_id q.1) |>.congr_deriv (by ring))
          exact (hInner.mul_const (a_k k (y - q.2))).congr_deriv (by ring)
        have hD2 : HasDerivAt (fun s => χ (s, q.2)) (fderiv ℝ χ q (1, 0)) q.1 := by
          simpa only [Function.comp_def, id_eq] using
            (hχCD.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
              ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
        exact hD2.unique hD1
      have hWeak := weak_dt_invertedHeight_of_velocity hL hReg humMeas humMemLp hVel
        hχCD hχComp (hχSubPad.trans (hBpadΩ.trans hΩSub))
      have hIdent : (∫ q : ℝ × ℝ, deriv (a_k k) (t - q.1) * a_k k (y - q.2) * G₀ q) = v_k k t y := by
        have hLHS1 : (∫ q : ℝ × ℝ, deriv (a_k k) (t - q.1) * a_k k (y - q.2) * G₀ q) =
            -(∫ q : ℝ × ℝ, G_inv q * fderiv ℝ χ q (1, 0)) := by
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          dsimp only
          rw [hχFderiv q]
          by_cases hq : q ∈ B_pad
          · dsimp only [G₀]; rw [Set.indicator_of_mem hq]; ring
          · have hNotχ : q ∉ tsupport χ := fun h => hq (hχSubPad h)
            have h0 : fderiv ℝ χ q = 0 := image_eq_zero_of_notMem_tsupport fun h' => hNotχ (tsupport_fderiv_subset ℝ h')
            have h0' : -deriv (a_k k) (t - q.1) * a_k k (y - q.2) = 0 := by rw [← hχFderiv q, h0]; simp
            dsimp only [G₀]; rw [Set.indicator_of_notMem hq, mul_zero, h0', mul_zero, neg_zero]
        have hRHS1 : v_k k t y = ∫ q : ℝ × ℝ, v q * χ q := by
          dsimp only [v_k]
          have hCovV := integral_sub_left_eq_self (fun q : ℝ × ℝ => K_k k ((t, y) - q) * v₀ q) volume (t, y)
          rw [show (∫ q : ℝ × ℝ, K_k k q * v₀ ((t, y) - q)) = ∫ q : ℝ × ℝ, K_k k ((t, y) - q) * v₀ q by
            simpa only [sub_sub_cancel] using hCovV]
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          by_cases hq : q ∈ B_pad
          · dsimp only [v₀, K_k, χ, Prod.fst_sub, Prod.snd_sub]; rw [Set.indicator_of_mem hq]; ring
          · dsimp only [v₀, K_k, Prod.fst_sub, Prod.snd_sub]
            rw [Set.indicator_of_notMem hq, mul_zero]
            have h0 : χ q = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (hχSubPad h)
            rw [h0, mul_zero]
        rw [hLHS1, ← hWeak, ← hRHS1]
      have hD2 := hD.2
      rwa [hIdent] at hD2
    · exact Eventually.of_forall fun r =>
        ((((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
          (((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
          hG₀Lp.aestronglyMeasurable
    · refine (hG₀Int.norm.const_mul (max Ma 0 * max Ma 0)).mono'
        (((((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
          (((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
          hG₀Lp.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
      have hA (u : ℝ) : |a_k k u| ≤ max Ma 0 := by
        by_cases hm : u ∈ tsupport (a_k k)
        · exact (hMa ⟨u, hm, rfl⟩).trans (le_max_left _ 0)
        · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right _ 0
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hA _) (hA _) (abs_nonneg _) (le_max_right _ 0)) (norm_nonneg _)
    · exact ((((haCD.continuous_deriv (by simp)).comp (continuous_const.sub continuous_fst)).mul
        (((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).aestronglyMeasurable.mul
        hG₀Lp.aestronglyMeasurable)
    · refine Eventually.of_forall fun q r _ => ?_
      have hA : |a_k k (y - q.2)| ≤ max Ma 0 := by
        by_cases hm : y - q.2 ∈ tsupport (a_k k)
        · exact (hMa ⟨y - q.2, hm, rfl⟩).trans (le_max_left _ 0)
        · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right _ 0
      have hD' : |deriv (a_k k) (r - q.1)| ≤ max Md 0 := by
        by_cases hm : r - q.1 ∈ tsupport (deriv (a_k k))
        · exact (hMd ⟨r - q.1, hm, rfl⟩).trans (le_max_left _ 0)
        · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right _ 0
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hD' hA (abs_nonneg _) (le_max_right _ 0)) (norm_nonneg _)
    · refine Eventually.of_forall fun q r _ => ?_
      have h1 : HasDerivAt (fun s => a_k k (s - q.1)) (deriv (a_k k) (r - q.1)) r := by
        simpa only [Function.comp_def, id_eq, mul_one] using!
          ((haCD.differentiable (by simp) (r - q.1)).hasDerivAt).comp r
          ((hasDerivAt_id r).sub_const q.1)
      exact (h1.mul_const (a_k k (y - q.2))).mul_const (G₀ q)
  -- Step 3: Smooth 1D FTC on `B_tx` for `r ↦ ψ r (G_k k r y + ε φ(r, y)) - ψ r (G_k k r y)`!
  let ψ_t (t x : ℝ) : ℝ := deriv (fun s => ψ s x) t
  let ψ_x (t x : ℝ) : ℝ := deriv (ψ t) x
  have hφDtC : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hEqZeroK (k : ℕ) :
      (∫ p in B_tx, ((ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_k k p.1 p.2)) +
        (v_k k p.1 p.2 + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) -
        v_k k p.1 p.2 * ψ_x p.1 (G_k k p.1 p.2))) = 0 := by
    let F_k (p : ℝ × ℝ) : ℝ :=
      (ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_k k p.1 p.2)) +
      (v_k k p.1 p.2 + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) -
      v_k k p.1 p.2 * ψ_x p.1 (G_k k p.1 p.2)
    have hFkC : Continuous F_k :=
      ((hψ.hContT.comp (continuous_fst.prodMk ((hGkCont k).add (continuous_const.mul hφ.continuous)))).sub
        (hψ.hContT.comp (continuous_fst.prodMk (hGkCont k)))).add
        (((hvkCont k).add (continuous_const.mul hφDtC)).mul
          (hψ.hCont1.comp (continuous_fst.prodMk ((hGkCont k).add (continuous_const.mul hφ.continuous))))) |>.sub
        ((hvkCont k).mul (hψ.hCont1.comp (continuous_fst.prodMk (hGkCont k))))
    have hIntB : Integrable F_k ((volume.restrict (Icc t_a t_b)).prod (volume.restrict (Icc y_a y_b))) := by
      have h1 := hFkC.continuousOn.integrableOn_compact (μ := volume) hBtxComp
      unfold IntegrableOn at h1; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    change (∫ p in B_tx, F_k p) = 0
    rw [show B_tx = Icc t_a t_b ×ˢ Icc y_a y_b from rfl, Measure.volume_eq_prod,
      ← Measure.prod_restrict, integral_prod_symm _ hIntB]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le htab.le]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t_a) (b := t_b)
      (f := fun r => ψ r (G_k k r y + ε * φ (r, y)) - ψ r (G_k k r y))
      (f' := fun r => F_k (r, y))
      (fun r hr => by
        rw [Set.uIcc_of_le htab.le] at hr
        have hD1 := hGkDeriv k r hr y hy
        have hDφ : HasDerivAt (fun s => ε * φ (s, y)) (ε * fderiv ℝ φ (r, y) (1, 0)) r :=
          ((hφ.differentiable (by simp) (r, y)).hasFDerivAt.comp_hasDerivAt r
            ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))).const_mul ε
        have hC1 := hasDerivAt_smoothCompactTest_comp_curve hψ (hD1.add hDφ)
        have hC2 := hasDerivAt_smoothCompactTest_comp_curve hψ hD1
        exact (hC1.sub hC2).congr_deriv (by dsimp only [F_k, ψ_t, ψ_x, Pi.add_apply]; ring))
      ((hFkC.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    rw [hFTC]
    have h1 : φ (t_b, y) = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl t_b) (hφSub h).1.2
    have h2 : φ (t_a, y) = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl t_a) (hφSub h).1.1
    rw [h1, h2, mul_zero, add_zero, add_zero, sub_self, sub_self, sub_self]
  -- Step 4: Pass `k → ∞` using uniform convergence `G_k → G_inv` on `B_tx` and `sepMollify_L2_tendsto` on `v_k → v`!
  have hGkUnif : ∀ ε' > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ B_tx, |G_k k p.1 p.2 - G_inv p| ≤ ε' := by
    intro ε' hε'
    have hUC := hBpadComp.uniformContinuousOn_of_continuous (hGCont.mono hBpadΩ)
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ', hδ'Pos, hδ'⟩ := hUC ε' hε'
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hαTend0) (min δ' (Δ_p / 2)) (lt_min hδ'Pos (half_pos hΔpPos))
    refine ⟨N, fun k hk p hp => ?_⟩
    have hrSmall : (α_k k).rOut < min δ' (Δ_p / 2) := by
      have h1 := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (α_k k).rOut_pos] at h1
    have hDiff : G_k k p.1 p.2 - G_inv p = ∫ q : ℝ × ℝ, K_k k q * (G₀ (p - q) - G_inv p) := by
      dsimp only [G_k]
      have hI1 : Integrable (fun q => K_k k q * G₀ (p - q)) volume :=
        (hKProps k).2.1.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) (hKProps k).1
          (hG₀Lp.locallyIntegrable one_le_two) p
      have hEqSub : (fun q => K_k k q * (G₀ (p - q) - G_inv p)) = fun q => K_k k q * G₀ (p - q) - K_k k q * G_inv p :=
        funext fun q => by ring
      rw [hEqSub, integral_sub hI1 ((hKProps k).2.2.2.1.mul_const (G_inv p)), integral_mul_const,
        (hKProps k).2.2.2.2.1, one_mul]
    rw [hDiff]
    have hI2 : Integrable (fun q => K_k k q * (G₀ (p - q) - G_inv p)) volume :=
      (((hKProps k).2.1.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) (hKProps k).1
        (hG₀Lp.locallyIntegrable one_le_two) p).sub ((hKProps k).2.2.2.1.mul_const (G_inv p))).congr
        (Eventually.of_forall fun q => by
          dsimp only [Pi.sub_apply, K_k, a_k, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring)
    calc |∫ q : ℝ × ℝ, K_k k q * (G₀ (p - q) - G_inv p)|
        = ‖∫ q : ℝ × ℝ, K_k k q * (G₀ (p - q) - G_inv p)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ q : ℝ × ℝ, ‖K_k k q * (G₀ (p - q) - G_inv p)‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ q : ℝ × ℝ, K_k k q * ε' := integral_mono hI2.norm ((hKProps k).2.2.2.1.mul_const ε') fun q => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hKProps k).2.2.1 q)]
          by_cases hq : ‖q‖ ≤ (α_k k).rOut
          · have hInPad : p - q ∈ B_pad := by
              have hq1 : |q.1| ≤ Δ_p / 2 := (le_max_left _ _).trans (hq.trans (hrSmall.le.trans (min_le_right _ _)))
              have hq2 : |q.2| ≤ Δ_p / 2 := (le_max_right _ _).trans (hq.trans (hrSmall.le.trans (min_le_right _ _)))
              have ha1 := abs_le.mp hq1; have ha2 := abs_le.mp hq2
              change p.1 - q.1 ∈ Icc (t_a - Δ_p) (t_b + Δ_p) ∧ p.2 - q.2 ∈ Icc (y_a - Δ_p) (y_b + Δ_p)
              exact ⟨⟨by linarith only [hp.1.1, ha1.2, hΔpPos], by linarith only [hp.1.2, ha1.1, hΔpPos]⟩,
                ⟨by linarith only [hp.2.1, ha2.2, hΔpPos], by linarith only [hp.2.2, ha2.1, hΔpPos]⟩⟩
            dsimp only [G₀]; rw [Set.indicator_of_mem hInPad]
            have hDist : dist (p - q) p < δ' := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hq.trans_lt (hrSmall.trans_le (min_le_left _ _))
            have hCl := hδ' (p - q) hInPad p (hBtxSubPad hp) hDist
            rw [Real.dist_eq] at hCl
            exact mul_le_mul_of_nonneg_left hCl.le ((hKProps k).2.2.1 q)
          · have hK0 : K_k k q = 0 := (hKProps k).2.2.2.2.2 q (lt_of_not_ge hq)
            dsimp only [K_k, a_k] at hK0 ⊢; rw [hK0, zero_mul, zero_mul]
      _ = ε' := by rw [integral_mul_const, (hKProps k).2.2.2.2.1, one_mul]
  have hvkL2 : Tendsto (fun k : ℕ => ∫ p : ℝ × ℝ, (v_k k p.1 p.2 - v₀ p) ^ 2) atTop (𝓝 0) :=
    sepMollify_L2_tendsto hαTend0 hαTend0 hv₀Lp
  have hLimZero :
      (∫ p in B_tx, ((ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) +
        (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) -
        v p * ψ_x p.1 (G_inv p))) = 0 := by
    haveI : IsFiniteMeasure (volume.restrict B_tx) := ⟨by rw [Measure.restrict_apply_univ]; exact hBtxComp.measure_lt_top⟩
    have hvIntB : IntegrableOn v B_tx := by
      have hTmp : IntegrableOn v₀ B_tx := (hv₀Lp.mono_measure Measure.restrict_le_self).integrable one_le_two
      exact hTmp.congr_fun (fun p hp => Set.indicator_of_mem (hBtxSubPad hp) _) hBtxMeas
    obtain ⟨B_ψ, hBψ0, hBψ⟩ := hψ.uniform_bounds
    obtain ⟨MG, hMG⟩ := hBtxComp.exists_bound_of_continuousOn (hGCont.mono hBoxΩ)
    obtain ⟨M_φ, hMφ0, hMφBnd, _⟩ := smooth_compact_grad_bounds hφ hφComp
    let R_x : ℝ := max MG 0 + |ε| * M_φ + 2
    let K_ψ : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R_x) R_x
    have hKψComp : IsCompact K_ψ := isCompact_Icc.prod isCompact_Icc
    have hUCt := hKψComp.uniformContinuousOn_of_continuous hψ.hContT.continuousOn
    have hUCx := hKψComp.uniformContinuousOn_of_continuous hψ.hCont1.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hUCt hUCx
    let C_vL1 : ℝ := ∫ p in B_tx, |v p|
    have hCvL1NN : 0 ≤ C_vL1 := setIntegral_nonneg hBtxMeas fun _ _ => abs_nonneg _
    have hTend : Tendsto (fun k : ℕ =>
        ∫ p in B_tx, ((ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_k k p.1 p.2)) +
          (v_k k p.1 p.2 + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) -
          v_k k p.1 p.2 * ψ_x p.1 (G_k k p.1 p.2)))
        atTop (𝓝 (∫ p in B_tx, ((ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) +
          (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) -
          v p * ψ_x p.1 (G_inv p)))) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      let V : ℝ := volume.real B_tx + 1
      have hVPos : 0 < V := by dsimp only [V]; linarith only [measureReal_nonneg (μ := volume) (s := B_tx)]
      let C_φt : ℝ := |ε| * M_φ + 1
      have hCφtPos : 0 < C_φt := by dsimp only [C_φt]; positivity
      obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hUCt (η / (10 * V)) (by positivity)
      obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := hUCx (η / (10 * (C_vL1 + C_φt * V))) (by positivity)
      obtain ⟨N₁, hN₁⟩ := hGkUnif (min 1 (min δ₁ δ₂) / 2) (by positivity)
      let δ_L2 : ℝ := (η / (10 * (B_ψ + 1) * (Real.sqrt (volume.real B_tx) + 1))) ^ 2
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hvkL2) δ_L2 (by positivity)
      refine ⟨max N₁ N₂, fun k hk => ?_⟩
      have hCloseG (p : ℝ × ℝ) (hp : p ∈ B_tx) : |G_k k p.1 p.2 - G_inv p| ≤ min 1 (min δ₁ δ₂) / 2 :=
        hN₁ k ((le_max_left _ _).trans hk) p hp
      have hL2Small : (∫ p in B_tx, |v_k k p.1 p.2 - v p|) ≤ Real.sqrt (volume.real B_tx) * Real.sqrt δ_L2 := by
        have hL2All : (∫ p : ℝ × ℝ, (v_k k p.1 p.2 - v₀ p) ^ 2) ≤ δ_L2 := by
          have h1 := hN₂ k ((le_max_right _ _).trans hk)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
          exact h1.le
        have hL2B : (∫ p in B_tx, (v_k k p.1 p.2 - v p) ^ 2) ≤ δ_L2 := by
          have hEqOn : (∫ p in B_tx, (v_k k p.1 p.2 - v p) ^ 2) = ∫ p in B_tx, (v_k k p.1 p.2 - v₀ p) ^ 2 :=
            setIntegral_congr_fun hBtxMeas fun p hp => by dsimp only [v₀]; rw [Set.indicator_of_mem (hBtxSubPad hp)]
          rw [hEqOn]
          have hIntGlob : Integrable (fun p : ℝ × ℝ => (v_k k p.1 p.2 - v₀ p) ^ 2) volume := by
            have hSubC : Integrable (fun p : ℝ × ℝ => (v_k k p.1 p.2 - v₀ p) ^ 2) volume := by
              -- `v_k k = K_k k * v₀` has compact support inside `B_pad + closedBall 0 (rOut k)`!
              let B_big := Metric.closedBall (0 : ℝ × ℝ) (max (max |t_a| |t_b|) (max |y_a| |y_b|) + 2 * Δ_p + 1)
              have hBigC : IsCompact B_big := isCompact_closedBall _ _
              have hSuppVk : ∀ p ∉ B_big, v_k k p.1 p.2 = 0 := fun p hp => by
                dsimp only [v_k]
                refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
                dsimp only [Pi.zero_apply]
                by_cases hq : ‖q‖ ≤ (α_k k).rOut
                · have hNotPad : p - q ∉ B_pad := fun hIn => hp (by
                    rw [Metric.mem_closedBall, dist_zero_right]
                    have hN1 : ‖p - q‖ ≤ max (max |t_a| |t_b|) (max |y_a| |y_b|) + Δ_p := by
                      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
                      constructor
                      · rw [abs_le]
                        exact ⟨by linarith only [hIn.1.1, neg_abs_le t_a, le_max_left |t_a| |t_b|, le_max_left (max |t_a| |t_b|) (max |y_a| |y_b|)],
                          by linarith only [hIn.1.2, le_abs_self t_b, le_max_right |t_a| |t_b|, le_max_left (max |t_a| |t_b|) (max |y_a| |y_b|)]⟩
                      · rw [abs_le]
                        exact ⟨by linarith only [hIn.2.1, neg_abs_le y_a, le_max_left |y_a| |y_b|, le_max_right (max |t_a| |t_b|) (max |y_a| |y_b|)],
                          by linarith only [hIn.2.2, le_abs_self y_b, le_max_right |y_a| |y_b|, le_max_right (max |t_a| |t_b|) (max |y_a| |y_b|)]⟩
                    have hTri : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by calc ‖p‖ = ‖(p - q) + q‖ := by rw [sub_add_cancel]
                      _ ≤ ‖p - q‖ + ‖q‖ := norm_add_le _ _
                    linarith only [hTri, hN1, hq, hαRad k, hΔpPos])
                  dsimp only [v₀]; rw [Set.indicator_of_notMem hNotPad, mul_zero]
                · have hK0 : K_k k q = 0 := (hKProps k).2.2.2.2.2 q (lt_of_not_ge hq)
                  rw [hK0, zero_mul]
              have hvkLp2 : MemLp (fun p : ℝ × ℝ => v_k k p.1 p.2) 2 volume :=
                ((hvkCont k).memLp_of_hasCompactSupport (hBigC.of_isClosed_subset (isClosed_tsupport _)
                  (closure_minimal (fun p hp => by by_contra hNot; exact Function.mem_support.mp hp (hSuppVk p hNot))
                    Metric.isClosed_closedBall)))
              exact (hvkLp2.sub hv₀Lp).integrable_sq
            exact hSubC
          exact (setIntegral_le_integral hIntGlob (Eventually.of_forall fun _ => sq_nonneg _)).trans hL2All
        have hvkLpB : MemLp (fun p : ℝ × ℝ => v_k k p.1 p.2) 2 (volume.restrict B_tx) := by
          obtain ⟨Mv, hMv⟩ := (hBtxComp.image (hvkCont k).norm).bddAbove
          exact MemLp.of_bound (hvkCont k).aestronglyMeasurable (max Mv 0)
            ((ae_restrict_mem hBtxMeas).mono fun p hp => (hMv ⟨p, hp, rfl⟩).trans (le_max_left _ 0))
        have hvLpB : MemLp v 2 (volume.restrict B_tx) :=
          hvLpDom.mono_measure (Measure.restrict_mono (hBoxΩ.trans hΩSub) le_rfl)
        exact setIntegral_abs_le_sqrt_mul_sqrt_sq hBtxMeas hBtxComp.measure_lt_top (hvkLpB.sub hvLpB) hL2B
      have hMemK (p : ℝ × ℝ) (hp : p ∈ B_tx) :
          (p.1, G_inv p) ∈ K_ψ ∧ (p.1, G_ε p.1 p.2) ∈ K_ψ ∧
          (p.1, G_k k p.1 p.2) ∈ K_ψ ∧ (p.1, G_k k p.1 p.2 + ε * φ p) ∈ K_ψ := by
        have ht01 : p.1 ∈ Icc (0 : ℝ) 1 := ⟨htaPos.le.trans hp.1.1, hp.1.2.trans htbLt1.le⟩
        have hGb : |G_inv p| ≤ max MG 0 := (hMG p hp).trans (le_max_left _ 0)
        have hφb : |ε * φ p| ≤ |ε| * M_φ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMφBnd p).1 (abs_nonneg _)
        have hGkb : |G_k k p.1 p.2 - G_inv p| ≤ 1 := (hCloseG p hp).trans (by linarith only [min_le_left (1 : ℝ) (min δ₁ δ₂)])
        have h1 := abs_le.mp hGb; have h2 := abs_le.mp hφb; have h3 := abs_le.mp hGkb
        have hεM0 : 0 ≤ |ε| * M_φ := mul_nonneg (abs_nonneg ε) hMφ0
        dsimp only [K_ψ, G_ε, R_x]
        refine ⟨⟨ht01, ⟨by linarith only [h1.1, hεM0], by linarith only [h1.2, hεM0]⟩⟩,
          ⟨ht01, ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩⟩,
          ⟨ht01, ⟨by linarith only [h1.1, h3.1, hεM0], by linarith only [h1.2, h3.2, hεM0]⟩⟩,
          ⟨ht01, ⟨by linarith only [h1.1, h2.1, h3.1], by linarith only [h1.2, h2.2, h3.2]⟩⟩⟩
      -- Integrability of both sides on `B_tx`
      have hI1 : IntegrableOn (fun p : ℝ × ℝ =>
          (ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_k k p.1 p.2)) +
          (v_k k p.1 p.2 + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) -
          v_k k p.1 p.2 * ψ_x p.1 (G_k k p.1 p.2)) B_tx :=
        ((((hψ.hContT.comp (continuous_fst.prodMk ((hGkCont k).add (continuous_const.mul hφ.continuous)))).sub
          (hψ.hContT.comp (continuous_fst.prodMk (hGkCont k)))).add
          (((hvkCont k).add (continuous_const.mul hφDtC)).mul
            (hψ.hCont1.comp (continuous_fst.prodMk ((hGkCont k).add (continuous_const.mul hφ.continuous)))))).sub
          ((hvkCont k).mul (hψ.hCont1.comp (continuous_fst.prodMk (hGkCont k))))).continuousOn.integrableOn_compact hBtxComp
      have hI2 : IntegrableOn (fun p : ℝ × ℝ =>
          (ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) +
          (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) -
          v p * ψ_x p.1 (G_inv p)) B_tx := by
        have hC1 : ContinuousOn (fun p : ℝ × ℝ => ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) B_tx :=
          (hψ.hContT.comp_continuousOn (continuousOn_fst.prodMk ((hGCont.mono hBoxΩ).add
            (continuousOn_const.mul hφ.continuous.continuousOn)))).sub
            (hψ.hContT.comp_continuousOn (continuousOn_fst.prodMk (hGCont.mono hBoxΩ)))
        have hC2 : ContinuousOn (fun p : ℝ × ℝ => (ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2)) B_tx :=
          (continuousOn_const.mul hφDtC.continuousOn).mul
            (hψ.hCont1.comp_continuousOn (continuousOn_fst.prodMk ((hGCont.mono hBoxΩ).add
              (continuousOn_const.mul hφ.continuous.continuousOn))))
        have hV1 : IntegrableOn (fun p : ℝ × ℝ => v p * (ψ_x p.1 (G_ε p.1 p.2) - ψ_x p.1 (G_inv p))) B_tx := by
          have hCS : ContinuousOn (fun p : ℝ × ℝ => ψ_x p.1 (G_ε p.1 p.2) - ψ_x p.1 (G_inv p)) B_tx :=
            (hψ.hCont1.comp_continuousOn (continuousOn_fst.prodMk ((hGCont.mono hBoxΩ).add
              (continuousOn_const.mul hφ.continuous.continuousOn)))).sub
              (hψ.hCont1.comp_continuousOn (continuousOn_fst.prodMk (hGCont.mono hBoxΩ)))
          refine (hvIntB.norm.const_mul (2 * B_ψ)).mono' (hvIntB.aestronglyMeasurable.mul (hCS.aestronglyMeasurable hBtxMeas)) ?_
          refine (ae_restrict_mem hBtxMeas).mono fun p hp => ?_
          have ht01 : p.1 ∈ Icc (0 : ℝ) 1 := ⟨htaPos.le.trans hp.1.1, hp.1.2.trans htbLt1.le⟩
          rw [norm_mul, mul_comm, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (abs_sub _ _).trans (by linarith only [(hBψ p.1 ht01 (G_ε p.1 p.2)).2.1, (hBψ p.1 ht01 (G_inv p)).2.1])
        have hSum : IntegrableOn (fun p : ℝ × ℝ =>
            (ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) +
            (ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) +
            v p * (ψ_x p.1 (G_ε p.1 p.2) - ψ_x p.1 (G_inv p))) B_tx :=
          ((hC1.integrableOn_compact hBtxComp).add (hC2.integrableOn_compact hBtxComp)).add hV1
        exact hSum.congr_fun (fun p _ => by ring) hBtxMeas
      have hDiffInt : IntegrableOn (fun p : ℝ × ℝ => |v_k k p.1 p.2 - v p|) B_tx :=
        (((hvkCont k).continuousOn.integrableOn_compact hBtxComp).sub hvIntB).abs
      have hvAbsInt : IntegrableOn (fun p : ℝ × ℝ => |v p|) B_tx := hvIntB.abs
      let c_1 : ℝ := 2 * (η / (10 * V)) + C_φt * (η / (10 * (C_vL1 + C_φt * V)))
      let c_2 : ℝ := 2 * B_ψ
      let c_3 : ℝ := 2 * (η / (10 * (C_vL1 + C_φt * V)))
      have hTerm23 : IntegrableOn (fun p : ℝ × ℝ => c_2 * |v_k k p.1 p.2 - v p| + c_3 * |v p|) B_tx :=
        (hDiffInt.const_mul c_2).add (hvAbsInt.const_mul c_3)
      have hDom : IntegrableOn (fun p : ℝ × ℝ => c_1 + (c_2 * |v_k k p.1 p.2 - v p| + c_3 * |v p|)) B_tx :=
        (integrableOn_const (hs := hBtxComp.measure_lt_top.ne)).add hTerm23
      rw [Real.dist_eq, ← integral_sub hI1 hI2, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
      have hLe := setIntegral_mono_on (hI1.sub hI2).norm hDom hBtxMeas fun p hp => by
        dsimp only [Pi.sub_apply]
        rw [Real.norm_eq_abs]
        have ht01 : p.1 ∈ Icc (0 : ℝ) 1 := ⟨htaPos.le.trans hp.1.1, hp.1.2.trans htbLt1.le⟩
        have hM := hMemK p hp
        have hDist1 : dist (p.1, G_k k p.1 p.2 + ε * φ p) (p.1, G_ε p.1 p.2) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          have hEq : G_k k p.1 p.2 + ε * φ p - G_ε p.1 p.2 = G_k k p.1 p.2 - G_inv p := by dsimp only [G_ε]; ring
          rw [hEq]
          exact (hCloseG p hp).trans_lt (by linarith only [min_le_right (1 : ℝ) (min δ₁ δ₂), min_le_left δ₁ δ₂, hδ₁Pos, hδ₂Pos])
        have hDist2 : dist (p.1, G_k k p.1 p.2) (p.1, G_inv p) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (hCloseG p hp).trans_lt (by linarith only [min_le_right (1 : ℝ) (min δ₁ δ₂), min_le_left δ₁ δ₂, hδ₁Pos, hδ₂Pos])
        have hDist1x : dist (p.1, G_k k p.1 p.2 + ε * φ p) (p.1, G_ε p.1 p.2) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          have hEq : G_k k p.1 p.2 + ε * φ p - G_ε p.1 p.2 = G_k k p.1 p.2 - G_inv p := by dsimp only [G_ε]; ring
          rw [hEq]
          exact (hCloseG p hp).trans_lt (by linarith only [min_le_right (1 : ℝ) (min δ₁ δ₂), min_le_right δ₁ δ₂, hδ₁Pos, hδ₂Pos])
        have hDist2x : dist (p.1, G_k k p.1 p.2) (p.1, G_inv p) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (hCloseG p hp).trans_lt (by linarith only [min_le_right (1 : ℝ) (min δ₁ δ₂), min_le_right δ₁ δ₂, hδ₁Pos, hδ₂Pos])
        have ht1 : |ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_ε p.1 p.2)| ≤ η / (10 * V) := by
          have h := hδ₁ _ hM.2.2.2 _ hM.2.1 hDist1; rw [Real.dist_eq] at h; exact h.le
        have ht2 : |ψ_t p.1 (G_k k p.1 p.2) - ψ_t p.1 (G_inv p)| ≤ η / (10 * V) := by
          have h := hδ₁ _ hM.2.2.1 _ hM.1 hDist2; rw [Real.dist_eq] at h; exact h.le
        have hx1 : |ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2)| ≤ η / (10 * (C_vL1 + C_φt * V)) := by
          have h := hδ₂ _ hM.2.2.2 _ hM.2.1 hDist1x; rw [Real.dist_eq] at h; exact h.le
        have hx2 : |ψ_x p.1 (G_k k p.1 p.2) - ψ_x p.1 (G_inv p)| ≤ η / (10 * (C_vL1 + C_φt * V)) := by
          have h := hδ₂ _ hM.2.2.1 _ hM.1 hDist2x; rw [Real.dist_eq] at h; exact h.le
        have hSplit :
            ((ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_k k p.1 p.2)) +
              (v_k k p.1 p.2 + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) -
              v_k k p.1 p.2 * ψ_x p.1 (G_k k p.1 p.2)) -
            ((ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) +
              (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) -
              v p * ψ_x p.1 (G_inv p)) =
            ((ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_ε p.1 p.2)) -
              (ψ_t p.1 (G_k k p.1 p.2) - ψ_t p.1 (G_inv p))) +
            (ε * fderiv ℝ φ p (1, 0)) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2)) +
            (v_k k p.1 p.2 - v p) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_k k p.1 p.2)) +
            v p * ((ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2)) -
              (ψ_x p.1 (G_k k p.1 p.2) - ψ_x p.1 (G_inv p))) := by ring
        rw [hSplit]
        have hP1 : |(ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_ε p.1 p.2)) -
            (ψ_t p.1 (G_k k p.1 p.2) - ψ_t p.1 (G_inv p))| ≤ 2 * (η / (10 * V)) :=
          (abs_sub _ _).trans (by linarith only [ht1, ht2])
        have hP2 : |(ε * fderiv ℝ φ p (1, 0)) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2))| ≤
            C_φt * (η / (10 * (C_vL1 + C_φt * V))) := by
          rw [abs_mul]
          have h1 : |ε * fderiv ℝ φ p (1, 0)| ≤ C_φt := by
            rw [abs_mul]; dsimp only [C_φt]
            linarith only [mul_le_mul_of_nonneg_left (hMφBnd p).2.1 (abs_nonneg ε)]
          exact mul_le_mul h1 hx1 (abs_nonneg _) hCφtPos.le
        have hP3 : |(v_k k p.1 p.2 - v p) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_k k p.1 p.2))| ≤
            c_2 * |v_k k p.1 p.2 - v p| := by
          rw [abs_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp only [c_2]
          exact (abs_sub _ _).trans (by linarith only [(hBψ p.1 ht01 (G_k k p.1 p.2 + ε * φ p)).2.1,
            (hBψ p.1 ht01 (G_k k p.1 p.2)).2.1])
        have hP4 : |v p * ((ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2)) -
            (ψ_x p.1 (G_k k p.1 p.2) - ψ_x p.1 (G_inv p)))| ≤ c_3 * |v p| := by
          rw [abs_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp only [c_3]
          exact (abs_sub _ _).trans (by linarith only [hx1, hx2])
        have hT1 := abs_add_le
          (((ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_ε p.1 p.2)) -
            (ψ_t p.1 (G_k k p.1 p.2) - ψ_t p.1 (G_inv p))) +
            (ε * fderiv ℝ φ p (1, 0)) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2)) +
            (v_k k p.1 p.2 - v p) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_k k p.1 p.2)))
          (v p * ((ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2)) -
            (ψ_x p.1 (G_k k p.1 p.2) - ψ_x p.1 (G_inv p))))
        have hT2 := abs_add_le
          (((ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_ε p.1 p.2)) -
            (ψ_t p.1 (G_k k p.1 p.2) - ψ_t p.1 (G_inv p))) +
            (ε * fderiv ℝ φ p (1, 0)) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2)))
          ((v_k k p.1 p.2 - v p) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_k k p.1 p.2)))
        have hT3 := abs_add_le
          ((ψ_t p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_t p.1 (G_ε p.1 p.2)) -
            (ψ_t p.1 (G_k k p.1 p.2) - ψ_t p.1 (G_inv p)))
          ((ε * fderiv ℝ φ p (1, 0)) * (ψ_x p.1 (G_k k p.1 p.2 + ε * φ p) - ψ_x p.1 (G_ε p.1 p.2)))
        dsimp only [c_1]
        linarith only [hT1, hT2, hT3, hP1, hP2, hP3, hP4]
      rw [integral_add (integrableOn_const (C := c_1) (hs := hBtxComp.measure_lt_top.ne)) hTerm23,
        integral_add (hDiffInt.const_mul c_2) (hvAbsInt.const_mul c_3),
        setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at hLe
      have hVolLeV : volume.real B_tx ≤ V := by dsimp only [V]; linarith
      have hB1 : volume.real B_tx * c_1 + c_3 * C_vL1 ≤ 5 * η / 10 := by
        have h1 : volume.real B_tx * (2 * (η / (10 * V))) ≤ 2 * η / 10 := by
          calc volume.real B_tx * (2 * (η / (10 * V))) ≤ V * (2 * (η / (10 * V))) :=
                mul_le_mul_of_nonneg_right hVolLeV (by positivity)
            _ = 2 * η / 10 := by field_simp [hVPos.ne']
        have h2 : (volume.real B_tx * C_φt + 2 * C_vL1) * (η / (10 * (C_vL1 + C_φt * V))) ≤ 2 * η / 10 := by
          have hNum : volume.real B_tx * C_φt + 2 * C_vL1 ≤ 2 * (C_vL1 + C_φt * V) := by
            nlinarith only [hVolLeV, hCφtPos, hCvL1NN, measureReal_nonneg (μ := volume) (s := B_tx)]
          calc (volume.real B_tx * C_φt + 2 * C_vL1) * (η / (10 * (C_vL1 + C_φt * V)))
              ≤ (2 * (C_vL1 + C_φt * V)) * (η / (10 * (C_vL1 + C_φt * V))) :=
                mul_le_mul_of_nonneg_right hNum (by positivity)
            _ = 2 * η / 10 := by field_simp [(by positivity : C_vL1 + C_φt * V ≠ 0)]
        have hEq : volume.real B_tx * c_1 + c_3 * C_vL1 =
            volume.real B_tx * (2 * (η / (10 * V))) +
            (volume.real B_tx * C_φt + 2 * C_vL1) * (η / (10 * (C_vL1 + C_φt * V))) := by
          dsimp only [c_1, c_3]; ring
        linarith only [h1, h2, hEq, hη]
      have hB2 : c_2 * (∫ p in B_tx, |v_k k p.1 p.2 - v p|) ≤ 2 * η / 10 := by
        have h1 := mul_le_mul_of_nonneg_left hL2Small (by dsimp only [c_2]; linarith only [hBψ0] : 0 ≤ c_2)
        have hSq : Real.sqrt δ_L2 = η / (10 * (B_ψ + 1) * (Real.sqrt (volume.real B_tx) + 1)) :=
          Real.sqrt_sq (by positivity)
        rw [hSq] at h1
        have h2 : c_2 * Real.sqrt (volume.real B_tx) ≤ 2 * (B_ψ + 1) * (Real.sqrt (volume.real B_tx) + 1) := by
          dsimp only [c_2]; nlinarith only [hBψ0, Real.sqrt_nonneg (volume.real B_tx)]
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ η / (10 * (B_ψ + 1) * (Real.sqrt (volume.real B_tx) + 1)))
        have h4 : 2 * (B_ψ + 1) * (Real.sqrt (volume.real B_tx) + 1) *
            (η / (10 * (B_ψ + 1) * (Real.sqrt (volume.real B_tx) + 1))) = 2 * η / 10 := by
          field_simp [(by linarith only [hBψ0] : B_ψ + 1 ≠ 0),
            (by linarith only [Real.sqrt_nonneg (volume.real B_tx)] : Real.sqrt (volume.real B_tx) + 1 ≠ 0)]
        have hEq : c_2 * (Real.sqrt (volume.real B_tx) * (η / (10 * (B_ψ + 1) * (Real.sqrt (volume.real B_tx) + 1)))) =
            (c_2 * Real.sqrt (volume.real B_tx)) * (η / (10 * (B_ψ + 1) * (Real.sqrt (volume.real B_tx) + 1))) := by ring
        linarith only [h1, h3, h4, hEq]
      exact hLe.trans_lt (by change _ < η; dsimp only [C_vL1] at hB1; linarith only [hB1, hB2, hη])
    exact tendsto_nhds_unique hTend (tendsto_const_nhds.congr fun k => (hEqZeroK k).symm)
  -- Step 5: Assemble `L_{ν_ε}(ψ) = ∫_{D_dom} (v + ε ∂_t φ) * ψ_x(t, G_ε)` and apply Young's inequality!
  have hLν : (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
      (∫ t in (0 : ℝ)..1, ∫ x, ψ_t t x ∂ν (clampUnitTime t)) =
      ∫ p in D_dom, v p * ψ_x p.1 (G_inv p) := by
    have hFM : Measurable (fun p : ℝ × ℝ => u_m p * deriv (ψ p.1) p.2) :=
      humMeas.mul hψ.hCont1.measurable
    rw [hVel ψ hψ, ← hΦMap, integral_map hΦAEM hFM.aestronglyMeasurable]
  -- Pushforward formula for any jointly continuous `F` against `ν_ε` vs `D_dom`:
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  obtain ⟨M_φ', hMφ'0, hMφ'Bnd, _⟩ := smooth_compact_grad_bounds hφ hφComp
  have hTailCont : ContinuousOn (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici p.2))
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := continuousOn_tail_of_regularLimit hL hReg
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    invertedHeight_tail_iff_and_map hM0 hRsPos (hReg.total (clampUnitTime t))
      (hSupp (clampUnitTime t))
      (hTailCont.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩)
  let R_all : ℝ := R_s + |ε| * M_φ' + 1
  have hGεBndDom (p : ℝ × ℝ) (hp : p ∈ D_dom) : G_ε p.1 p.2 ∈ Icc (-R_all) R_all := by
    have h1 := ((hSlice p.1 hp.1).1 p.2 hp.2).1
    have h2 : |ε * φ p| ≤ |ε| * M_φ' := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMφ'Bnd p).1 (abs_nonneg _)
    have h3 := abs_le.mp h2
    dsimp only [G_ε, R_all]
    exact ⟨by linarith only [h1.1, h3.1], by linarith only [h1.2, h3.2]⟩
  have hPushε (F : ℝ → ℝ → ℝ) (hFC : Continuous (Function.uncurry F)) :
      (∫ t in (0 : ℝ)..1, ∫ x, F t x ∂ν_ε (clampUnitTime t)) =
        ∫ p in D_dom, F p.1 (G_ε p.1 p.2) := by
    have hKComp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R_all) R_all) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨BF, hBF⟩ := hKComp.exists_bound_of_continuousOn hFC.continuousOn
    have hIntProd : Integrable (fun p : ℝ × ℝ => F p.1 (G_ε p.1 p.2))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 M))) := by
      haveI : IsFiniteMeasure (volume.restrict D_dom) := ⟨by
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top⟩
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hGεAEM2 : AEMeasurable (fun p : ℝ × ℝ => (p.1, G_ε p.1 p.2)) (volume.restrict D_dom) :=
        measurable_fst.aemeasurable.prodMk (hGinvAEM.add (continuous_const.mul hφ.continuous).aemeasurable)
      refine (integrable_const (max BF 0)).mono' (hFC.measurable.comp_aemeasurable hGεAEM2).aestronglyMeasurable ?_
      refine (ae_restrict_mem hDMeas).mono fun p hp => ?_
      exact (hBF (p.1, G_ε p.1 p.2) ⟨Ioo_subset_Icc_self hp.1, hGεBndDom p hp⟩).trans (le_max_left _ 0)
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      show D_dom = Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod _ hIntProd]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have htc : (clampUnitTime t : ℝ) = t := clampUnitTime_eq (Ioo_subset_Icc_self ht)
    rw [hν_εDef (clampUnitTime t), if_pos (by rwa [htc])]
    have hEqG : (fun y => invertedHeight (ν (clampUnitTime (clampUnitTime t : ℝ))) y +
        ε * φ ((clampUnitTime t : ℝ), y)) = G_ε t := funext fun y => by rw [htc]
    rw [hEqG]
    exact integral_map (hGεMeas t ht) (hFC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hPush0 (F : ℝ → ℝ → ℝ) (hFC : Continuous (Function.uncurry F)) :
      (∫ t in (0 : ℝ)..1, ∫ x, F t x ∂ν (clampUnitTime t)) =
        ∫ p in D_dom, F p.1 (G_inv p) := by
    have hFM : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1 p.2)
        (Measure.map Φ (volume.restrict D_dom)) := hFC.aestronglyMeasurable
    rw [← (integral_regularLimitWeightedMeasure hL hReg hFC).2, ← hΦMap,
      integral_map hΦAEM hFM]
  -- Combine `hLν`, `hPushε`, `hPush0`, and `hLimZero` to get exact formula for `L_{ν_ε}(ψ)`!
  have hIntB_ψt : IntegrableOn (fun p : ℝ × ℝ => ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) B_tx :=
    ((hψ.hContT.comp_continuousOn (continuousOn_fst.prodMk ((hGCont.mono hBoxΩ).add
      (continuousOn_const.mul hφ.continuous.continuousOn)))).sub
      (hψ.hContT.comp_continuousOn (continuousOn_fst.prodMk (hGCont.mono hBoxΩ)))).integrableOn_compact hBtxComp
  have hIntB_v : IntegrableOn (fun p : ℝ × ℝ =>
      (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) - v p * ψ_x p.1 (G_inv p)) B_tx := by
    haveI : IsFiniteMeasure (volume.restrict B_tx) := ⟨by rw [Measure.restrict_apply_univ]; exact hBtxComp.measure_lt_top⟩
    obtain ⟨B_ψ, hBψ0, hBψ⟩ := hψ.uniform_bounds
    have hvIntB : IntegrableOn v B_tx := by
      have hTmp : IntegrableOn v₀ B_tx := (hv₀Lp.mono_measure Measure.restrict_le_self).integrable one_le_two
      exact hTmp.congr_fun (fun p hp => Set.indicator_of_mem (hBtxSubPad hp) _) hBtxMeas
    have hC2 : IntegrableOn (fun p : ℝ × ℝ => (ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2)) B_tx :=
      ((continuousOn_const.mul hφDtC.continuousOn).mul
        (hψ.hCont1.comp_continuousOn (continuousOn_fst.prodMk ((hGCont.mono hBoxΩ).add
          (continuousOn_const.mul hφ.continuous.continuousOn))))).integrableOn_compact hBtxComp
    have hCS : ContinuousOn (fun p : ℝ × ℝ => ψ_x p.1 (G_ε p.1 p.2) - ψ_x p.1 (G_inv p)) B_tx :=
      (hψ.hCont1.comp_continuousOn (continuousOn_fst.prodMk ((hGCont.mono hBoxΩ).add
        (continuousOn_const.mul hφ.continuous.continuousOn)))).sub
        (hψ.hCont1.comp_continuousOn (continuousOn_fst.prodMk (hGCont.mono hBoxΩ)))
    have hV1 : IntegrableOn (fun p : ℝ × ℝ => v p * (ψ_x p.1 (G_ε p.1 p.2) - ψ_x p.1 (G_inv p))) B_tx := by
      refine (hvIntB.norm.const_mul (2 * B_ψ)).mono' (hvIntB.aestronglyMeasurable.mul (hCS.aestronglyMeasurable hBtxMeas)) ?_
      refine (ae_restrict_mem hBtxMeas).mono fun p hp => ?_
      have ht01 : p.1 ∈ Icc (0 : ℝ) 1 := ⟨htaPos.le.trans hp.1.1, hp.1.2.trans htbLt1.le⟩
      rw [norm_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by linarith only [(hBψ p.1 ht01 (G_ε p.1 p.2)).2.1, (hBψ p.1 ht01 (G_inv p)).2.1]))
        (norm_nonneg _)
    have hVC : IntegrableOn (fun p : ℝ × ℝ =>
        v p * (ψ_x p.1 (G_ε p.1 p.2) - ψ_x p.1 (G_inv p)) +
        (ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2)) B_tx := hV1.add hC2
    exact hVC.congr_fun (fun p _ => by ring) hBtxMeas
  have hLimSplit : -(∫ p in B_tx, (ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p))) =
      ∫ p in B_tx, ((v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) - v p * ψ_x p.1 (G_inv p)) := by
    have hEq : (fun p : ℝ × ℝ => (ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) +
        (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) - v p * ψ_x p.1 (G_inv p)) =
        fun p => (ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) +
          ((v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) - v p * ψ_x p.1 (G_inv p)) :=
      funext fun p => by ring
    rw [hEq, integral_add hIntB_ψt hIntB_v] at hLimZero
    linarith only [hLimZero]
  obtain ⟨B_ψ, hBψ0, hBψ⟩ := hψ.uniform_bounds
  haveI : IsFiniteMeasure (volume.restrict D_dom) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top⟩
  have hGεAEM2 : AEMeasurable (fun p : ℝ × ℝ => (p.1, G_ε p.1 p.2)) (volume.restrict D_dom) :=
    measurable_fst.aemeasurable.prodMk (hGinvAEM.add (continuous_const.mul hφ.continuous).aemeasurable)
  have hψtεInt : IntegrableOn (fun p : ℝ × ℝ => ψ_t p.1 (G_ε p.1 p.2)) D_dom := by
    refine (integrable_const B_ψ).mono' (hψ.hContT.measurable.comp_aemeasurable hGεAEM2).aestronglyMeasurable ?_
    refine (ae_restrict_mem hDMeas).mono fun p hp => ?_
    rw [Real.norm_eq_abs]; exact (hBψ p.1 (Ioo_subset_Icc_self hp.1) (G_ε p.1 p.2)).2.2.2.1
  have hψt0Int : IntegrableOn (fun p : ℝ × ℝ => ψ_t p.1 (G_inv p)) D_dom := by
    refine (integrable_const B_ψ).mono' (hψ.hContT.measurable.comp_aemeasurable hΦAEM).aestronglyMeasurable ?_
    refine (ae_restrict_mem hDMeas).mono fun p hp => ?_
    rw [Real.norm_eq_abs]; exact (hBψ p.1 (Ioo_subset_Icc_self hp.1) (G_inv p)).2.2.2.1
  have hLνε : (∫ x, ψ 1 x ∂ν_ε unitTimeOne) - (∫ x, ψ 0 x ∂ν_ε unitTimeZero) -
      (∫ t in (0 : ℝ)..1, ∫ x, ψ_t t x ∂ν_ε (clampUnitTime t)) =
      ∫ p in D_dom, (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) := by
    rw [hEqOut unitTimeOne (fun h => not_lt_of_ge htbLt1.le h.2),
      hEqOut unitTimeZero (fun h => not_lt_of_ge htaPos.le h.1),
      hPushε ψ_t hψ.hContT]
    have hLν' : (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) =
        (∫ p in D_dom, ψ_t p.1 (G_inv p)) + (∫ p in D_dom, v p * ψ_x p.1 (G_inv p)) := by
      have h1 := hLν; rw [hPush0 ψ_t hψ.hContT] at h1; linarith only [h1]
    rw [hLν']
    have hDiffT : (∫ p in D_dom, ψ_t p.1 (G_inv p)) - (∫ p in D_dom, ψ_t p.1 (G_ε p.1 p.2)) =
        -(∫ p in B_tx, (ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p))) := by
      have h1 : (∫ p in D_dom, (ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p))) =
          ∫ p in B_tx, (ψ_t p.1 (G_ε p.1 p.2) - ψ_t p.1 (G_inv p)) := by
        refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hDMeas (hBoxΩ.trans hΩSub) fun p hp => ?_
        have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp.2
          ⟨Ioo_subset_Icc_self (hφSub h).1, Ioo_subset_Icc_self (hφSub h).2⟩
        dsimp only [G_ε]; rw [h0, mul_zero, add_zero, sub_self]
      rw [← h1, integral_sub hψtεInt hψt0Int]; ring
    have hIntDom1 : IntegrableOn (fun p : ℝ × ℝ => (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2)) D_dom := by
      have hV1 : IntegrableOn (fun p : ℝ × ℝ => v p + ε * fderiv ℝ φ p (1, 0)) D_dom :=
        (hvLpDom.integrable one_le_two).add ((integrable_const (|ε| * M_φ')).mono'
          (continuous_const.mul hφDtC).aestronglyMeasurable
          (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMφ'Bnd p).2.1 (abs_nonneg _)))
      refine (hV1.norm.const_mul B_ψ).mono' (hV1.aestronglyMeasurable.mul (hψ.hCont1.measurable.comp_aemeasurable hGεAEM2).aestronglyMeasurable) ?_
      refine (ae_restrict_mem hDMeas).mono fun p hp => ?_
      rw [norm_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBψ p.1 (Ioo_subset_Icc_self hp.1) (G_ε p.1 p.2)).2.1 (norm_nonneg _)
    have hIntDom2 : IntegrableOn (fun p : ℝ × ℝ => v p * ψ_x p.1 (G_inv p)) D_dom := by
      refine ((hvLpDom.integrable one_le_two).norm.const_mul B_ψ).mono'
        (hvLpDom.aestronglyMeasurable.mul (hψ.hCont1.measurable.comp_aemeasurable hΦAEM).aestronglyMeasurable) ?_
      refine (ae_restrict_mem hDMeas).mono fun p hp => ?_
      rw [norm_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBψ p.1 (Ioo_subset_Icc_self hp.1) (G_inv p)).2.1 (norm_nonneg _)
    have hDiffV : (∫ p in D_dom, ((v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) - v p * ψ_x p.1 (G_inv p))) =
        ∫ p in B_tx, ((v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2) - v p * ψ_x p.1 (G_inv p)) := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hDMeas (hBoxΩ.trans hΩSub) fun p hp => ?_
      have hNot : p ∉ tsupport φ := fun h => hp.2 ⟨Ioo_subset_Icc_self (hφSub h).1, Ioo_subset_Icc_self (hφSub h).2⟩
      have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport hNot
      have h0d : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hNot (tsupport_fderiv_subset ℝ h')
      dsimp only [G_ε]; simp [h0, h0d]
    rw [← hDiffV, integral_sub hIntDom1 hIntDom2] at hLimSplit
    linarith only [hDiffT, hLimSplit]
  -- Now apply pointwise Young's inequality `a * b - (1 / 2) * b² ≤ (1 / 2) * a²` on `D_dom`!
  unfold benamouBrenierDual
  have hQε : (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν_ε (clampUnitTime t)) =
      ∫ p in D_dom, (ψ_x p.1 (G_ε p.1 p.2)) ^ 2 :=
    hPushε (fun t x => (ψ_x t x) ^ 2) (hψ.hCont1.pow 2)
  change ((∫ x, ψ 1 x ∂ν_ε unitTimeOne) - (∫ x, ψ 0 x ∂ν_ε unitTimeZero) -
      (∫ t in (0 : ℝ)..1, ∫ x, ψ_t t x ∂ν_ε (clampUnitTime t))) -
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν_ε (clampUnitTime t)) ≤ _
  rw [hLνε, hQε]
  have hφtLp : MemLp (fun p : ℝ × ℝ => ε * fderiv ℝ φ p (1, 0)) 2 (volume.restrict D_dom) :=
    MemLp.of_bound (continuous_const.mul hφDtC).aestronglyMeasurable (|ε| * M_φ')
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMφ'Bnd p).2.1 (abs_nonneg _))
  have hψxLp : MemLp (fun p : ℝ × ℝ => ψ_x p.1 (G_ε p.1 p.2)) 2 (volume.restrict D_dom) :=
    MemLp.of_bound (hψ.hCont1.measurable.comp_aemeasurable hGεAEM2).aestronglyMeasurable B_ψ
      ((ae_restrict_mem hDMeas).mono fun p hp => by rw [Real.norm_eq_abs]; exact (hBψ p.1 (Ioo_subset_Icc_self hp.1) (G_ε p.1 p.2)).2.1)
  have hIntA : IntegrableOn (fun p : ℝ × ℝ => (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2)) D_dom :=
    (hvLpDom.add hφtLp).integrable_mul hψxLp
  have hIntB : IntegrableOn (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (ψ_x p.1 (G_ε p.1 p.2)) ^ 2) D_dom :=
    hψxLp.integrable_sq.const_mul (1 / 2)
  have hIntRHS : IntegrableOn (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (v p + ε * fderiv ℝ φ p (1, 0)) ^ 2) D_dom :=
    (hvLpDom.add hφtLp).integrable_sq.const_mul (1 / 2)
  have hYoung : (∫ p in D_dom, (v p + ε * fderiv ℝ φ p (1, 0)) * ψ_x p.1 (G_ε p.1 p.2)) -
      (1 / 2 : ℝ) * (∫ p in D_dom, (ψ_x p.1 (G_ε p.1 p.2)) ^ 2) ≤
      (1 / 2 : ℝ) * (∫ p in D_dom, (v p + ε * fderiv ℝ φ p (1, 0)) ^ 2) := by
    rw [← integral_const_mul, ← integral_sub hIntA hIntB, ← integral_const_mul]
    exact setIntegral_mono_on (hIntA.sub hIntB) hIntRHS hDMeas fun p _ => by
      nlinarith only [sq_nonneg ((v p + ε * fderiv ℝ φ p (1, 0)) - ψ_x p.1 (G_ε p.1 p.2))]
  -- Expand `(1 / 2) ∫_{D_dom} (v + ε ∂_t φ)²` and collapse the `∂_t φ` terms to `B_tx`!
  have hExpand : (1 / 2 : ℝ) * (∫ p in D_dom, (v p + ε * fderiv ℝ φ p (1, 0)) ^ 2) =
      (1 / 2 : ℝ) * (∫ p in D_dom, (v p) ^ 2) +
      ε * (∫ p in B_tx, v p * fderiv ℝ φ p (1, 0)) +
      (ε ^ 2 / 2) * (∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2) := by
    have hI_v2 : IntegrableOn (fun p : ℝ × ℝ => (v p) ^ 2) D_dom := hvLpDom.integrable_sq
    have hI_vφ : IntegrableOn (fun p : ℝ × ℝ => 2 * ε * (v p * fderiv ℝ φ p (1, 0))) D_dom := by
      have h1 := hvLpDom.integrable_mul hφtLp
      exact (h1.const_mul 2).congr (Eventually.of_forall fun p => by dsimp only [Pi.mul_apply]; ring)
    have hI_φ2 : IntegrableOn (fun p : ℝ × ℝ => ε ^ 2 * (fderiv ℝ φ p (1, 0)) ^ 2) D_dom :=
      hφtLp.integrable_sq.congr (Eventually.of_forall fun p => by ring)
    have hI_12 : IntegrableOn (fun p : ℝ × ℝ => (v p) ^ 2 + 2 * ε * (v p * fderiv ℝ φ p (1, 0))) D_dom :=
      hI_v2.add hI_vφ
    have hSq : (∫ p in D_dom, (v p + ε * fderiv ℝ φ p (1, 0)) ^ 2) =
        (∫ p in D_dom, (v p) ^ 2) + 2 * ε * (∫ p in D_dom, v p * fderiv ℝ φ p (1, 0)) +
          ε ^ 2 * (∫ p in D_dom, (fderiv ℝ φ p (1, 0)) ^ 2) := by
      have hEqF : (fun p : ℝ × ℝ => (v p + ε * fderiv ℝ φ p (1, 0)) ^ 2) =
          fun p => ((v p) ^ 2 + 2 * ε * (v p * fderiv ℝ φ p (1, 0))) + ε ^ 2 * (fderiv ℝ φ p (1, 0)) ^ 2 :=
        funext fun p => by ring
      rw [hEqF, integral_add hI_12 hI_φ2, integral_add hI_v2 hI_vφ, integral_const_mul, integral_const_mul]
    have hCol1 : (∫ p in D_dom, v p * fderiv ℝ φ p (1, 0)) = ∫ p in B_tx, v p * fderiv ℝ φ p (1, 0) := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hDMeas (hBoxΩ.trans hΩSub) fun p hp => ?_
      have hNot : p ∉ tsupport φ := fun h => hp.2 ⟨Ioo_subset_Icc_self (hφSub h).1, Ioo_subset_Icc_self (hφSub h).2⟩
      have h0 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hNot (tsupport_fderiv_subset ℝ h')
      simp [h0]
    have hCol2 : (∫ p in D_dom, (fderiv ℝ φ p (1, 0)) ^ 2) = ∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2 := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hDMeas (hBoxΩ.trans hΩSub) fun p hp => ?_
      have hNot : p ∉ tsupport φ := fun h => hp.2 ⟨Ioo_subset_Icc_self (hφSub h).1, Ioo_subset_Icc_self (hφSub h).2⟩
      have h0 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hNot (tsupport_fderiv_subset ℝ h')
      simp [h0]
    rw [hSq, hCol1, hCol2]; ring
  rw [hExpand, hvSqEq] at hYoung
  linarith only [hYoung, hKinLe]

/-! ### Part 4: Main Theorem — Strict-Slope Hydrodynamic Limit Solves the Inverse-Height PDE -/

set_option maxHeartbeats 1200000 in
/-- **Main Strict-Slope PDE Theorem (`strictSlope_limit_solves_inverseHeight_PDE`)**:
Let `ν` be the hydrodynamic limit for strict-slope endpoints `(strictSlopeProfile δ G, strictSlopeProfile δ H)`
with `L ^ (3 / 2 : ℝ) = (m : ℝ)` (`1 ≤ m`). On ANY open region `Ω ⊆ Ioo 0 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ))`
where the inverse height `G_inv(t, y) := invertedHeight (ν (clampUnitTime t)) y` is vertically
bi-Lipschitz with constants `0 < c_lo ≤ c_hi`, `G_inv` is classically `C²` on `Ω` and solves the
inverse-height elliptic PDE `SatisfiesInverseHeightEquation G_inv p` (`G_tt + π² G_y⁻⁴ G_yy = 0`)
at EVERY `p ∈ Ω`, with `c_lo ≤ -inverseHeightPartialY G_inv p ≤ c_hi`. -/
theorem strictSlope_limit_solves_inverseHeight_PDE {L U δ : ℝ} {m : ℕ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H)
    (hLim : IsTallFixedBridgeLimit L (strictSlopeProfile δ G) (strictSlopeProfile δ H) ν)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩSub : Ω ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ)))
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    (hBiLip : ∀ t y₁ y₂ : ℝ, (t, y₁) ∈ Ω → (t, y₂) ∈ Ω → y₁ ≤ y₂ →
      c_lo * (y₂ - y₁) ≤
        invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ∧
      invertedHeight (ν (clampUnitTime t)) y₁ - invertedHeight (ν (clampUnitTime t)) y₂ ≤
        c_hi * (y₂ - y₁)) :
    let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
    ContDiffOn ℝ 2 G_inv Ω ∧
    (∀ p ∈ Ω, SatisfiesInverseHeightEquation G_inv p) ∧
    (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY G_inv p ∧ -inverseHeightPartialY G_inv p ≤ c_hi) := by
  intro G_inv
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  -- Step 1: Variational optimality + Riesz velocity `u_m` + weak partials `(v, g_y)`
  obtain ⟨hReg, hCube, K_ν, hKν0, hBB, hMin⟩ :=
    strictSlope_variational_optimality hL hU hδ hm hLm hG hH hLim
  obtain ⟨u_m, humMeas, humMemLp, hKinLe, hVel⟩ :=
    exists_velocity_of_benamouBrenier_bound hL hReg hKν0 hBB
  obtain ⟨_, hΦAEM, hΦMap⟩ := measurePreserving_invertedHeight hL hReg
  let v : ℝ × ℝ → ℝ := fun p => u_m (p.1, G_inv p)
  let g_y : ℝ × ℝ → ℝ := invHeightWeakDy ν Ω
  have hGCont : ContinuousOn G_inv Ω :=
    continuousOn_invertedHeight_of_biLip hL hReg hΩ hΩSub hclo hchi hBiLip
  obtain ⟨hgyMeas, hgyBnd, _, hWeakDyBox⟩ :=
    invHeightWeakDy_props hL hReg hΩ hΩSub hclo hchi hBiLip
  have hvLpDom : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)) := by
    have humMap : MemLp u_m 2 (Measure.map (fun p : ℝ × ℝ => (p.1, G_inv p)) (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M))) := by
      rwa [hΦMap]
    exact humMap.comp_of_map hΦAEM
  -- Step 2: Prove classical `C²` + PDE on every square ball `B = Metric.ball p₀ r` with `closedBall p₀ r ⊆ Ω`!
  have hLocal (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ Ω) :
      ∃ r > (0 : ℝ), Metric.ball p₀ r ⊆ Ω ∧
        ContDiffOn ℝ 2 G_inv (Metric.ball p₀ r) ∧
        (∀ p ∈ Metric.ball p₀ r, SatisfiesInverseHeightEquation G_inv p) ∧
        (∀ p ∈ Metric.ball p₀ r, c_lo ≤ -inverseHeightPartialY G_inv p ∧ -inverseHeightPartialY G_inv p ≤ c_hi) := by
    obtain ⟨r₀, hr₀Pos, hBallSub⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
    let r : ℝ := r₀ / 2
    have hrPos : 0 < r := half_pos hr₀Pos
    have hClosSub : Metric.closedBall p₀ r ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀Pos)).trans hBallSub
    let t_a : ℝ := p₀.1 - r
    let t_b : ℝ := p₀.1 + r
    let y_a : ℝ := p₀.2 - r
    let y_b : ℝ := p₀.2 + r
    have htab : t_a < t_b := by dsimp only [t_a, t_b]; linarith
    have hyab : y_a < y_b := by dsimp only [y_a, y_b]; linarith
    have hBallEq : Metric.ball p₀ r = Ioo t_a t_b ×ˢ Ioo y_a y_b := by
      ext ⟨t, y⟩
      simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, mem_prod, mem_Ioo, t_a, t_b, y_a, y_b]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hClosEq : Metric.closedBall p₀ r = Icc t_a t_b ×ˢ Icc y_a y_b := by
      ext ⟨t, y⟩
      simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, mem_prod, mem_Icc, t_a, t_b, y_a, y_b]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hBoxΩ : Icc t_a t_b ×ˢ Icc y_a y_b ⊆ Ω := hClosEq ▸ hClosSub
    have hBallΩ : Metric.ball p₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hClosSub
    have htaPos : 0 < t_a := (hΩSub (hBoxΩ (show (t_a, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨le_rfl, htab.le⟩, ⟨le_rfl, hyab.le⟩⟩))).1.1
    have htbLt1 : t_b < 1 := (hΩSub (hBoxΩ (show (t_b, y_a) ∈ Icc t_a t_b ×ˢ Icc y_a y_b from ⟨⟨htab.le, le_rfl⟩, ⟨le_rfl, hyab.le⟩⟩))).1.2
    -- Uniform interior density bound `C₀` on `Icc t_a t_b`
    let δ_0 : ℝ := min t_a (1 - t_b) / 2
    have hδ0Mem : δ_0 ∈ Ioo (0 : ℝ) (1 / 2) := by
      dsimp only [δ_0]
      have h1m : 0 < 1 - t_b := sub_pos.mpr htbLt1
      refine ⟨div_pos (lt_min htaPos h1m) two_pos, ?_⟩
      have : min t_a (1 - t_b) ≤ 1 / 2 := by
        rcases le_total t_a (1 - t_b) with h | h
        · rw [min_eq_left h]; linarith only [h, htab]
        · rw [min_eq_right h]; linarith only [h, htab]
      linarith only [this]
    obtain ⟨C₀, hC₀Pos, hC₀Int⟩ := hReg.interiorDensity δ_0 hδ0Mem
    have hC₀Dens (t : ℝ) (ht : t ∈ Icc t_a t_b) :
        ∃ ρ : ℝ → ℝ, Integrable ρ volume ∧
          ν (clampUnitTime t) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
          ∀ x : ℝ, 0 ≤ ρ x ∧ ρ x ≤ C₀ := by
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨htaPos.le.trans ht.1, ht.2.trans htbLt1.le⟩
      have htc : (clampUnitTime t : ℝ) = t := clampUnitTime_eq ht01
      exact hC₀Int (clampUnitTime t)
        (by rw [htc]; dsimp only [δ_0]; linarith only [ht.1, min_le_left t_a (1 - t_b), htaPos])
        (by rw [htc]; dsimp only [δ_0]; linarith only [ht.2, min_le_right t_a (1 - t_b), htbLt1])
    -- Derive weak nonlinear Euler–Lagrange equation on `Metric.ball p₀ r`!
    have hWeakEL (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ)
        (hφSub : tsupport φ ⊆ Metric.ball p₀ r) :
        (∫ p : ℝ × ℝ, (v p * fderiv ℝ φ p (1, 0) + inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1))) = 0 := by
      have hφSubBox : tsupport φ ⊆ Ioo t_a t_b ×ˢ Ioo y_a y_b := hBallEq ▸ hφSub
      obtain ⟨M_φ, hMφ0, hMφBnd, hMφLip⟩ := smooth_compact_grad_bounds hφ hφComp
      let B_tx : Set (ℝ × ℝ) := Icc t_a t_b ×ˢ Icc y_a y_b
      have hBtxMeas : MeasurableSet B_tx := measurableSet_Icc.prod measurableSet_Icc
      have hBtxComp : IsCompact B_tx := isCompact_Icc.prod isCompact_Icc
      haveI : IsFiniteMeasure (volume.restrict B_tx) := ⟨by rw [Measure.restrict_apply_univ]; exact hBtxComp.measure_lt_top⟩
      let ε₀ : ℝ := min 1 (min (1 / (2 * C₀ * (M_φ + 1))) (c_lo / (2 * (M_φ + 1))))
      have hε₀Pos : 0 < ε₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
      let I_EL : ℝ := ∫ p in B_tx, (v p * fderiv ℝ φ p (1, 0) + inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1))
      let C_2 : ℝ := (1 / 2 : ℝ) * (∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2) +
        (Real.pi ^ 2 / 6) * volume.real B_tx * (M_φ ^ 2 * (3 * c_hi + c_lo) / (c_lo ^ 3 * (c_lo / 2) ^ 2))
      have hC2NN : 0 ≤ C_2 := by
        dsimp only [C_2]
        have h1 : 0 ≤ ∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2 := setIntegral_nonneg hBtxMeas fun _ _ => sq_nonneg _
        have h2 : 0 ≤ volume.real B_tx := measureReal_nonneg
        have h3 : 0 ≤ M_φ ^ 2 * (3 * c_hi + c_lo) / (c_lo ^ 3 * (c_lo / 2) ^ 2) := by
          have : 0 < c_hi := hclo.trans_le hchi; positivity
        positivity
      -- For every `ε` with `|ε| ≤ ε₀`: `0 ≤ ε * I_EL + C_2 * ε ^ 2`!
      have hQuad (ε : ℝ) (hε : |ε| ≤ ε₀) : 0 ≤ ε * I_EL + C_2 * ε ^ 2 := by
        have hε1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
        have hεC0 : |ε| ≤ 1 / (2 * C₀ * (M_φ + 1)) := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hεClo : |ε| ≤ c_lo / (2 * (M_φ + 1)) := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
        let ν_ε : UnitTime → Measure ℝ := fun t =>
          if (t : ℝ) ∈ Ioo (0 : ℝ) 1 then
            Measure.map (fun y => G_inv (t, y) + ε * φ (t, y)) (volume.restrict (Ioo 0 M))
          else ν t
        obtain ⟨hRegε, hEqOut, hSlope, hGεMeas⟩ :=
          rankPerturbation_regular hL hReg hΩ hΩSub hclo hchi hBiLip htab hyab hBoxΩ
            hφ hφComp hφSubBox hMφ0 hMφBnd hMφLip hC₀Pos hC₀Dens hε1 hεC0
        obtain ⟨hCubeε, hCubeDiff⟩ :=
          rankPerturbation_cube_diff hL hReg hRegε hCube hΩ hΩSub hclo hchi hBiLip htab hyab hBoxΩ
            hφ hφSubBox hMφ0 hMφBnd hC₀Pos hεClo (fun _ => rfl) hEqOut hSlope hGεMeas
        let K_comp : ℝ := K_ν + ε * (∫ p in B_tx, v p * fderiv ℝ φ p (1, 0)) +
          (ε ^ 2 / 2) * (∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2)
        have hBBε : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν_ε ψ ≤ K_comp :=
          fun ψ hψ => rankPerturbation_benamouBrenier_bound hL hReg hRegε humMeas humMemLp hKinLe hVel
            hΩ hΩSub hclo hchi hBiLip htab hyab hBoxΩ hφ hφComp hφSubBox (fun _ => rfl) hEqOut hGεMeas hψ
        have hOpt := hMin ν_ε K_comp hRegε hCubeε hBBε
        -- Rational second-order upper bound on `(-g_y - ε φ_y)⁻¹ ^ 2 - (-g_y)⁻¹ ^ 2` on `B_tx`!
        let c_rem : ℝ := M_φ ^ 2 * (3 * c_hi + c_lo) / (c_lo ^ 3 * (c_lo / 2) ^ 2)
        have hCubeLe : (∫ p in B_tx, ((-g_y p - ε * fderiv ℝ φ p (0, 1))⁻¹ ^ 2 - (-g_y p)⁻¹ ^ 2)) ≤
            ε * (∫ p in B_tx, (2 * (-g_y p)⁻¹ ^ 3) * fderiv ℝ φ p (0, 1)) + volume.real B_tx * c_rem * ε ^ 2 := by
          have hDyM : Measurable (fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1)) :=
            ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
          have hILHS : IntegrableOn (fun p : ℝ × ℝ => (-g_y p - ε * fderiv ℝ φ p (0, 1))⁻¹ ^ 2 - (-g_y p)⁻¹ ^ 2) B_tx := by
            have hM : Measurable (fun p : ℝ × ℝ => (-g_y p - ε * fderiv ℝ φ p (0, 1))⁻¹ ^ 2 - (-g_y p)⁻¹ ^ 2) :=
              (((hgyMeas.neg.sub (measurable_const.mul hDyM)).inv).pow_const 2).sub ((hgyMeas.neg.inv).pow_const 2)
            refine (integrable_const ((c_lo / 2)⁻¹ ^ 2 + c_lo⁻¹ ^ 2)).mono' hM.aestronglyMeasurable ?_
            refine (ae_restrict_mem hBtxMeas).mono fun p hp => ?_
            have h1 := hgyBnd p (hBoxΩ hp)
            have h2 : |ε * fderiv ℝ φ p (0, 1)| ≤ c_lo / 2 := by
              rw [abs_mul]
              have ha : |ε| * |fderiv ℝ φ p (0, 1)| ≤ (c_lo / (2 * (M_φ + 1))) * (M_φ + 1) :=
                mul_le_mul hεClo ((hMφBnd p).2.2.trans (by linarith)) (abs_nonneg _) (by positivity)
              have hb : (c_lo / (2 * (M_φ + 1))) * (M_φ + 1) = c_lo / 2 := by
                field_simp [(by linarith only [hMφ0] : M_φ + 1 ≠ 0)]
              linarith only [ha, hb]
            have hWεGe : c_lo / 2 ≤ -g_y p - ε * fderiv ℝ φ p (0, 1) := by linarith only [h1.1, (abs_le.mp h2).2]
            rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            exact add_le_add
              (pow_le_pow_left₀ (inv_nonneg.mpr ((half_pos hclo).le.trans hWεGe)) (inv_anti₀ (half_pos hclo) hWεGe) 2)
              (pow_le_pow_left₀ (inv_nonneg.mpr (hclo.le.trans h1.1)) (inv_anti₀ hclo h1.1) 2)
          have hIFirst : IntegrableOn (fun p : ℝ × ℝ => (2 * (-g_y p)⁻¹ ^ 3) * fderiv ℝ φ p (0, 1)) B_tx := by
            have hM : Measurable (fun p : ℝ × ℝ => (2 * (-g_y p)⁻¹ ^ 3) * fderiv ℝ φ p (0, 1)) :=
              (measurable_const.mul ((hgyMeas.neg.inv).pow_const 3)).mul hDyM
            refine (integrable_const (2 * c_lo⁻¹ ^ 3 * M_φ)).mono' hM.aestronglyMeasurable ?_
            refine (ae_restrict_mem hBtxMeas).mono fun p hp => ?_
            have h1 := hgyBnd p (hBoxΩ hp)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
              abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (hclo.le.trans h1.1)) 3)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (inv_nonneg.mpr (hclo.le.trans h1.1)) (inv_anti₀ hclo h1.1) 3) two_pos.le)
              (hMφBnd p).2.2 (abs_nonneg _) (by positivity)
          have hIRHS : IntegrableOn (fun p : ℝ × ℝ => ε * ((2 * (-g_y p)⁻¹ ^ 3) * fderiv ℝ φ p (0, 1)) + c_rem * ε ^ 2) B_tx :=
            (hIFirst.const_mul ε).add (integrableOn_const (hs := hBtxComp.measure_lt_top.ne))
          have hMono := setIntegral_mono_on hILHS hIRHS hBtxMeas fun p hp => by
            let w : ℝ := -g_y p
            let d : ℝ := fderiv ℝ φ p (0, 1)
            have hwB := hgyBnd p (hBoxΩ hp)
            have hwPos : 0 < w := hclo.trans_le hwB.1
            have hεdB : |ε * d| ≤ c_lo / 2 := by
              rw [abs_mul]
              have ha : |ε| * |d| ≤ (c_lo / (2 * (M_φ + 1))) * (M_φ + 1) :=
                mul_le_mul hεClo ((hMφBnd p).2.2.trans (by linarith)) (abs_nonneg _) (by positivity)
              have hb : (c_lo / (2 * (M_φ + 1))) * (M_φ + 1) = c_lo / 2 := by
                field_simp [(by linarith only [hMφ0] : M_φ + 1 ≠ 0)]
              linarith only [ha, hb]
            have hwdGe : c_lo / 2 ≤ w - ε * d := by linarith only [hwB.1, (abs_le.mp hεdB).2]
            have hwdPos : 0 < w - ε * d := (half_pos hclo).trans_le hwdGe
            have hAlg : (w - ε * d)⁻¹ ^ 2 - w⁻¹ ^ 2 - ε * (2 * w⁻¹ ^ 3 * d) =
                (ε ^ 2 * d ^ 2 * (3 * w - 2 * (ε * d))) / (w ^ 3 * (w - ε * d) ^ 2) := by
              field_simp [hwPos.ne', hwdPos.ne']; ring
            have hNum : d ^ 2 * (3 * w - 2 * (ε * d)) ≤ M_φ ^ 2 * (3 * c_hi + c_lo) := by
              have h1 : d ^ 2 ≤ M_φ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMφBnd p).2.2 2
              have h2 : 0 ≤ 3 * w - 2 * (ε * d) := by linarith only [hwB.1, (abs_le.mp hεdB).2, hclo]
              have h3 : 3 * w - 2 * (ε * d) ≤ 3 * c_hi + c_lo := by linarith only [hwB.2, (abs_le.mp hεdB).1]
              exact mul_le_mul h1 h3 h2 (sq_nonneg M_φ)
            have hDen : c_lo ^ 3 * (c_lo / 2) ^ 2 ≤ w ^ 3 * (w - ε * d) ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ hclo.le hwB.1 3) (pow_le_pow_left₀ (half_pos hclo).le hwdGe 2)
                (by positivity) (by positivity)
            have hFrac : (ε ^ 2 * d ^ 2 * (3 * w - 2 * (ε * d))) / (w ^ 3 * (w - ε * d) ^ 2) ≤ c_rem * ε ^ 2 := by
              have hEq1 : (ε ^ 2 * d ^ 2 * (3 * w - 2 * (ε * d))) / (w ^ 3 * (w - ε * d) ^ 2) =
                  ((d ^ 2 * (3 * w - 2 * (ε * d))) / (w ^ 3 * (w - ε * d) ^ 2)) * ε ^ 2 := by ring
              rw [hEq1]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
              exact div_le_div₀ (by have : 0 < c_hi := hclo.trans_le hchi; positivity) hNum (by positivity) hDen
            change (w - ε * d)⁻¹ ^ 2 - w⁻¹ ^ 2 ≤ ε * (2 * w⁻¹ ^ 3 * d) + c_rem * ε ^ 2
            linarith only [hAlg, hFrac]
          rw [integral_add (hIFirst.const_mul ε) (integrableOn_const (hs := hBtxComp.measure_lt_top.ne)),
            integral_const_mul, setIntegral_const, smul_eq_mul] at hMono
          linarith only [hMono, show volume.real B_tx * (c_rem * ε ^ 2) = volume.real B_tx * c_rem * ε ^ 2 by ring]
        -- Match `(Real.pi ^ 2 / 6) * (2 * (-g_y p)⁻¹ ^ 3) = inverseHeightFlux (g_y p)` on `B_tx`!
        have hFluxEq : (Real.pi ^ 2 / 6) * (∫ p in B_tx, (2 * (-g_y p)⁻¹ ^ 3) * fderiv ℝ φ p (0, 1)) =
            ∫ p in B_tx, inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hBtxMeas fun p hp => ?_
          have h1 := hgyBnd p (hBoxΩ hp)
          have hNeg : g_y p ≠ 0 := by linarith only [h1.1, hclo]
          unfold inverseHeightFlux
          have hZp : g_y p ^ (-(3 : ℤ)) = (g_y p ^ (3 : ℕ))⁻¹ := by
            rw [show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
          have hPow : ((-g_y p)⁻¹) ^ 3 = -(g_y p ^ (3 : ℕ))⁻¹ := by
            rw [inv_neg, neg_pow, inv_pow]; norm_num
          rw [hZp, hPow]; ring
        have hIELSplit : I_EL = (∫ p in B_tx, v p * fderiv ℝ φ p (1, 0)) +
            (∫ p in B_tx, inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1)) := by
          have hDtC : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0)) :=
            (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
          have hI1 : IntegrableOn (fun p : ℝ × ℝ => v p * fderiv ℝ φ p (1, 0)) B_tx :=
            (hvLpDom.mono_measure (Measure.restrict_mono (hBoxΩ.trans hΩSub) le_rfl)).integrable_mul
              (MemLp.of_bound (p := 2) hDtC.aestronglyMeasurable M_φ (Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs]; exact (hMφBnd p).2.1))
          have hDyM : Measurable (fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1)) :=
            ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
          have hI2 : IntegrableOn (fun p : ℝ × ℝ => inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1)) B_tx := by
            have hM : Measurable (fun p : ℝ × ℝ => inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1)) := by
              unfold inverseHeightFlux
              exact (measurable_const.mul (hgyMeas.pow_const (-3 : ℤ))).mul hDyM
            refine (integrable_const ((Real.pi ^ 2 / 3) * c_lo⁻¹ ^ 3 * M_φ)).mono' hM.aestronglyMeasurable ?_
            refine (ae_restrict_mem hBtxMeas).mono fun p hp => ?_
            have h1 := hgyBnd p (hBoxΩ hp)
            unfold inverseHeightFlux
            rw [show g_y p ^ (-(3 : ℤ)) = (g_y p ^ (3 : ℕ))⁻¹ by
                rw [show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast],
              Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 3), abs_inv, abs_pow,
              show |g_y p| = -g_y p from abs_of_neg (by linarith only [h1.1, hclo]), ← inv_pow]
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (inv_nonneg.mpr (hclo.le.trans h1.1)) (inv_anti₀ hclo h1.1) 3) (by positivity))
              (hMφBnd p).2.2 (abs_nonneg _) (by positivity)
          exact integral_add hI1 hI2
        have hPiPos : 0 ≤ Real.pi ^ 2 / 6 := by positivity
        have hCubeScaled := mul_le_mul_of_nonneg_left hCubeLe hPiPos
        have hDiffOpt : 0 ≤ ε * (∫ p in B_tx, v p * fderiv ℝ φ p (1, 0)) +
            (ε ^ 2 / 2) * (∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2) +
            (Real.pi ^ 2 / 6) * ((∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_ε t x) ^ 3) -
              (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν t x) ^ 3)) := by
          dsimp only [K_comp] at hOpt; linarith only [hOpt]
        rw [hCubeDiff] at hDiffOpt
        change 0 ≤ ε * (∫ p in B_tx, v p * fderiv ℝ φ p (1, 0)) +
            (ε ^ 2 / 2) * (∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2) +
            (Real.pi ^ 2 / 6) * (∫ p in B_tx, ((-g_y p - ε * fderiv ℝ φ p (0, 1))⁻¹ ^ 2 - (-g_y p)⁻¹ ^ 2)) at hDiffOpt
        have hCombined : 0 ≤ ε * (∫ p in B_tx, v p * fderiv ℝ φ p (1, 0)) +
            (ε ^ 2 / 2) * (∫ p in B_tx, (fderiv ℝ φ p (1, 0)) ^ 2) +
            (Real.pi ^ 2 / 6) * (ε * (∫ p in B_tx, (2 * (-g_y p)⁻¹ ^ 3) * fderiv ℝ φ p (0, 1)) +
              volume.real B_tx * c_rem * ε ^ 2) := by
          linarith only [hDiffOpt, hCubeScaled]
        dsimp only [C_2, c_rem] at hCombined ⊢
        rw [hIELSplit]
        have hAlg2 : (Real.pi ^ 2 / 6) * (ε * ∫ p in B_tx, 2 * (-g_y p)⁻¹ ^ 3 * fderiv ℝ φ p (0, 1)) =
            ε * (∫ p in B_tx, inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1)) := by
          rw [← hFluxEq]; ring
        linarith only [hCombined, hAlg2]
      -- Send `ε → 0+` and `ε → 0-` to conclude `I_EL = 0`!
      have hIEL0 : I_EL = 0 := by
        apply le_antisymm
        · by_contra! hPos
          let ε_neg : ℝ := -(min ε₀ (I_EL / (2 * (C_2 + 1))))
          have hεPos : 0 < min ε₀ (I_EL / (2 * (C_2 + 1))) := lt_min hε₀Pos (by positivity)
          have hεLe : |ε_neg| ≤ ε₀ := by
            dsimp only [ε_neg]; rw [abs_neg, abs_of_pos hεPos]; exact min_le_left _ _
          have hQ := hQuad ε_neg hεLe
          have hLe2 : min ε₀ (I_EL / (2 * (C_2 + 1))) ≤ I_EL / (2 * (C_2 + 1)) := min_le_right _ _
          have hC2Le : C_2 * min ε₀ (I_EL / (2 * (C_2 + 1))) < I_EL := by
            have h1 : C_2 * min ε₀ (I_EL / (2 * (C_2 + 1))) ≤ (C_2 + 1) * (I_EL / (2 * (C_2 + 1))) :=
              mul_le_mul (by linarith) hLe2 hεPos.le (by positivity)
            have h2 : (C_2 + 1) * (I_EL / (2 * (C_2 + 1))) = I_EL / 2 := by
              field_simp [(by linarith only [hC2NN] : C_2 + 1 ≠ 0)]
            linarith only [h1, h2, hPos]
          dsimp only [ε_neg] at hQ
          nlinarith only [hQ, hεPos, hC2Le]
        · by_contra! hNeg
          have hNegPos : 0 < -I_EL := neg_pos.mpr hNeg
          let ε_pos : ℝ := min ε₀ ((-I_EL) / (2 * (C_2 + 1)))
          have hεPos : 0 < ε_pos := lt_min hε₀Pos (by positivity)
          have hεLe : |ε_pos| ≤ ε₀ := by rw [abs_of_pos hεPos]; exact min_le_left _ _
          have hQ := hQuad ε_pos hεLe
          have hLe2 : ε_pos ≤ (-I_EL) / (2 * (C_2 + 1)) := min_le_right _ _
          have hC2Le : C_2 * ε_pos < -I_EL := by
            have h1 : C_2 * ε_pos ≤ (C_2 + 1) * ((-I_EL) / (2 * (C_2 + 1))) :=
              mul_le_mul (by linarith) hLe2 hεPos.le (by positivity)
            have h2 : (C_2 + 1) * ((-I_EL) / (2 * (C_2 + 1))) = (-I_EL) / 2 := by
              field_simp [(by linarith only [hC2NN] : C_2 + 1 ≠ 0)]
            linarith only [h1, h2, hNeg]
          nlinarith only [hQ, hεPos, hC2Le]
      -- Collapse global integral to `B_tx` and apply `hIEL0`!
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B_tx) (fun p hp => by
        have hNot : p ∉ tsupport φ := fun h => hp ⟨Ioo_subset_Icc_self (hφSubBox h).1, Ioo_subset_Icc_self (hφSubBox h).2⟩
        have h0 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hNot (tsupport_fderiv_subset ℝ h')
        simp [h0])]
      exact hIEL0
    -- Invoke `weakEL_to_classical_inverseHeight` on `Metric.ball p₀ r`!
    have hRes := weakEL_to_classical_inverseHeight (Ω := Metric.ball p₀ r) Metric.isOpen_ball
      hclo hchi (hGCont.mono hBallΩ)
      (fun K _ hK => hvLpDom.mono_measure (Measure.restrict_mono (hK.trans (hBallΩ.trans hΩSub)) le_rfl))
      (fun K hKComp hK => by
        haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
        refine MemLp.of_bound hgyMeas.aestronglyMeasurable c_hi ?_
        refine (ae_restrict_mem hKComp.measurableSet).mono fun p hp => ?_
        have h1 := hgyBnd p (hBallΩ (hK hp))
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith only [h1.2], by linarith only [h1.1, hclo, hchi]⟩)
      ((ae_restrict_mem measurableSet_ball).mono fun p hp => hgyBnd p (hBallΩ hp))
      (fun ψ hψ hψComp hψSub => weak_dt_invertedHeight_of_velocity hL hReg humMeas humMemLp hVel
        hψ hψComp (hψSub.trans (hBallΩ.trans hΩSub)))
      (fun ψ hψ hψComp hψSub => hWeakDyBox t_a t_b y_a y_b htab hyab hBoxΩ ψ hψ hψComp (hBallEq ▸ hψSub))
      hWeakEL
    exact ⟨r, hrPos, hBallΩ, hRes.1, hRes.2.1, hRes.2.2⟩
  -- Step 3: Glue local balls over all `p₀ ∈ Ω`!
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨r, hr, _, hCD2, _, _⟩ := hLocal p hp
    exact (hCD2.contDiffAt (Metric.ball_mem_nhds p hr)).contDiffWithinAt
  · obtain ⟨r, hr, _, _, hPDE, _⟩ := hLocal p hp
    exact hPDE p (Metric.mem_ball_self hr)
  · obtain ⟨r, hr, _, _, _, hBnd⟩ := hLocal p hp
    exact hBnd p (Metric.mem_ball_self hr)

end

end AggarwalHuang

