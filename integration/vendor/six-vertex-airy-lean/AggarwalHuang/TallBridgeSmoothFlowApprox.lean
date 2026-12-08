import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.MeasureTheory.Function.L2Space
import AggarwalHuang.TallBridgeMatytsinDuality

/-!
# Weak Velocity Representation and Smooth Hydrodynamic Flow Approximation

Provides the Benamou–Brenier Hilbert-space representation and smooth hydrodynamic flow
approximation for Milestone 3 Target 1:
1. `exists_weakVelocity_of_benamouBrenier`: given a `TallBridgeRegularLimit L G H ν` with
   bounded compactly supported endpoint densities `ρ₀, ρ₁` and Benamou–Brenier dual bound
   `∀ ψ, SmoothCompactTest ψ → benamouBrenierDual ν ψ ≤ K`, constructs a Borel measurable
   velocity field `u : ℝ → ℝ → ℝ` via `ContinuousLinearMap.extend` and Fréchet–Riesz
   representation (`InnerProductSpace.toDual`) on the closed subspace of spatial gradients
   in `L²(ρ dt dx)`, satisfying `(1 / 2) ∫₀¹ ∫ u² ρ ≤ K` and the weak continuity equation.
2. `moll1D_l1_tendsto` and `density_tallTailApprox_of_l1_le`: `L¹` convergence of 1D symmetric
   mollification and conversion to `TallTailApprox`.
3. `exists_smoothHydroFlow_approx`: given `(ν, ρ₀, ρ₁, u)` with finite cubic and kinetic
   action, constructs for ANY tolerances `ε > 0, δ_end > 0` a smooth compactly supported
   hydrodynamic flow `flow : SmoothHydroFlow M R₀` (with **fixed** radius
   `R₀ = max (max R_s R_end) 1 + 4`, independent of `ε, δ_end`) via time-collar extension,
   separable 2D mollification (`HasCompactSupport.contDiff_convolution_right`), and a smooth
   positive density floor `D = ρ_fin + (1 - χ) > 0`, satisfying:
   - `TallTailApprox δ_end` at both `t = 0` and `t = 1`, and
   - `dysonFlowAction flow ≤ K + (π² / 6) ∫₀¹ ∫ ρ³ + logEnergy ρ₁ - logEnergy ρ₀ + ε`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Convolution InnerProductSpace

noncomputable section

/-! ### Part 1: Weak Velocity via Fréchet–Riesz Representation in `L²(ρ dt dx)` -/

/-- Space-time weighted measure `dμ_ν = 1_{(0, 1)}(t) ρ(t, x) dt dx`. -/
def regularLimitSpaceTimeMeasure (ν : UnitTime → Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (regularLimitDensity ν p.1 p.2))

private theorem regularLimitSpaceTimeMeasure_total {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν) :
    regularLimitSpaceTimeMeasure ν univ = ENNReal.ofReal (L ^ (3 / 2 : ℝ)) := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hρMeas, hρNN, _, _, hρWD⟩ := regularLimitDensity_props hL hReg
  have hρM : Measurable (fun p : ℝ × ℝ => regularLimitDensity ν p.1 p.2) := hρMeas
  unfold regularLimitSpaceTimeMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hρM.ennreal_ofReal.aemeasurable]
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ x : ℝ, ENNReal.ofReal (regularLimitDensity ν t x)) = ENNReal.ofReal M := by
    have hTot := hReg.total (clampUnitTime t)
    rw [(hρWD t ht).2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hTot
    exact hTot
  rw [setLIntegral_congr_fun measurableSet_Ioo hSlice, setLIntegral_const, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one]; rfl

private theorem integral_regularLimitSpaceTime_eq_interval {L : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    (∫ p : ℝ × ℝ, F p.1 p.2 ∂regularLimitSpaceTimeMeasure ν) =
      ∫ t in (0 : ℝ)..1, ∫ x, F t x ∂ν (clampUnitTime t) := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSuppν⟩ := hReg.compactSupport
  obtain ⟨hρMeas, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, _, hρWD⟩ := regularLimitDensity_props hL hReg
  have hρM : Measurable (fun p : ℝ × ℝ => regularLimitDensity ν p.1 p.2) := hρMeas
  let R : ℝ := max R_s R_ρ
  have hR0 : 0 < R := lt_of_lt_of_le hRsPos (le_max_left _ _)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R)
  have hIntProd : Integrable (fun p : ℝ × ℝ => F p.1 p.2 * regularLimitDensity ν p.1 p.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    have hMeasP : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1 p.2 * regularLimitDensity ν p.1 p.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
      (hF.aestronglyMeasurable.mul hρM.aestronglyMeasurable)
    have hIntρ : Integrable (fun p : ℝ × ℝ => regularLimitDensity ν p.1 p.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
      refine ⟨hρM.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (f := fun p : ℝ × ℝ => regularLimitDensity ν p.1 p.2)
        (ae_of_all _ fun p => hρNN p.1 p.2)]
      have hTot := regularLimitSpaceTimeMeasure_total hL hReg
      unfold regularLimitSpaceTimeMeasure at hTot
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hTot
      rw [hTot]; exact ENNReal.ofReal_lt_top
    refine (hIntρ.const_mul (max B 0)).mono' hMeasP ?_
    have hAE : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod volume, p.1 ∈ Ioo (0 : ℝ) 1 := by
      rw [show (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure ℝ) =
        (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) by
          rw [← Measure.prod_restrict, Measure.restrict_univ]]
      exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun p hp => hp.1
    filter_upwards [hAE] with ⟨t, x⟩ ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρNN t x)]
    by_cases hx : |x| ≤ R
    · have h1 := (hB (t, x) ⟨Ioo_subset_Icc_self ht, abs_le.mp hx⟩).trans (le_max_left _ 0)
      rw [Real.norm_eq_abs] at h1
      exact mul_le_mul_of_nonneg_right h1 (hρNN t x)
    · have hOut : R_ρ < |x| := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hx)
      rw [hρSupp t x (Or.inr hOut), mul_zero, mul_zero]
  unfold regularLimitSpaceTimeMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hρM.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hEqSmul : (fun p : ℝ × ℝ => (ENNReal.ofReal (regularLimitDensity ν p.1 p.2)).toReal • F p.1 p.2) =
      fun p => F p.1 p.2 * regularLimitDensity ν p.1 p.2 := funext fun p => by
    rw [ENNReal.toReal_ofReal (hρNN p.1 p.2), smul_eq_mul, mul_comm]
  rw [hEqSmul, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ hIntProd, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hρMt : Measurable (fun x : ℝ => regularLimitDensity ν t x) :=
    hρM.comp (measurable_const.prodMk measurable_id)
  rw [(hρWD t ht).2, integral_withDensity_eq_integral_toReal_smul hρMt.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x; rw [ENNReal.toReal_ofReal (hρNN t x), smul_eq_mul, mul_comm]

set_option maxHeartbeats 1200000 in
/-- **Benamou–Brenier Weak Velocity Existence (`exists_weakVelocity_of_benamouBrenier`)**:
if `benamouBrenierDual ν ψ ≤ K` for every `SmoothCompactTest ψ`, then `0 ≤ K` and there exists
a jointly Borel-measurable velocity field `u : ℝ → ℝ → ℝ` with finite kinetic energy
`(1 / 2) ∫₀¹ ∫ u² ρ ≤ K` solving the weak continuity equation against every `SmoothCompactTest ψ`. -/
theorem exists_weakVelocity_of_benamouBrenier {L K B_end R_end : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} {ρ₀ ρ₁ : ℝ → ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    (hBend : 0 ≤ B_end) (hRend : 0 ≤ R_end)
    (hρ₀M : Measurable ρ₀) (hρ₁M : Measurable ρ₁)
    (hρ₀WD : ν unitTimeZero = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)))
    (hρ₁WD : ν unitTimeOne = volume.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hρ₀Bnd : ∀ x, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ B_end) (hρ₁Bnd : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ B_end)
    (hρ₀Supp : ∀ x, R_end < |x| → ρ₀ x = 0) (hρ₁Supp : ∀ x, R_end < |x| → ρ₁ x = 0)
    (hBB : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν ψ ≤ K) :
    let ρ := regularLimitDensity ν
    0 ≤ K ∧
    ∃ u : ℝ → ℝ → ℝ,
      Measurable (Function.uncurry u) ∧
      Integrable (fun p : ℝ × ℝ => (u p.1 p.2) ^ 2 * ρ p.1 p.2)
        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
      (1 / 2 : ℝ) * (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (u p.1 p.2) ^ 2 * ρ p.1 p.2) ≤ K ∧
      ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ →
        (∫ x : ℝ, ψ 1 x * ρ₁ x) - (∫ x : ℝ, ψ 0 x * ρ₀ x) -
          (∫ t in (0 : ℝ)..1, ∫ x : ℝ, deriv (fun s => ψ s x) t * ρ t x) =
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), deriv (ψ p.1) p.2 * (u p.1 p.2 * ρ p.1 p.2) := by
  intro ρ
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hρMeas, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, _, hρWD⟩ := regularLimitDensity_props hL hReg
  have hρM : Measurable (fun p : ℝ × ℝ => regularLimitDensity ν p.1 p.2) := hρMeas
  let μ := regularLimitSpaceTimeMeasure ν
  have hμTot : μ univ = ENNReal.ofReal M := regularLimitSpaceTimeMeasure_total hL hReg
  haveI : IsFiniteMeasure μ := ⟨by rw [hμTot]; exact ENNReal.ofReal_lt_top⟩
  have hK0 : 0 ≤ K := by
    have hZ : SmoothCompactTest (fun _ _ => (0 : ℝ)) :=
      smoothCompactTest_of_contDiffTop zero_lt_one contDiff_const fun _ _ _ => rfl
    have h0 := hBB _ hZ
    unfold benamouBrenierDual at h0; simp at h0; exact h0
  -- Helper: any `SmoothCompactTest ψ` has `D_x ψ ∈ MemLp _ 2 μ`
  have hMemLpDx {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      MemLp (Function.uncurry fun t => deriv (ψ t)) 2 μ := by
    obtain ⟨B, hB0, hB⟩ := hψ.uniform_bounds
    refine MemLp.of_bound hψ.hCont1.aestronglyMeasurable B ?_
    have hAE : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Ioo (0 : ℝ) 1 := by
      unfold μ regularLimitSpaceTimeMeasure
      rw [ae_withDensity_iff hρM.ennreal_ofReal]
      exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun p hp _ => hp.1
    filter_upwards [hAE] with ⟨t, x⟩ ht
    rw [Real.norm_eq_abs]; exact (hB t (Ioo_subset_Icc_self ht) x).2.1
  -- Helper: `‖toLp (D_x ψ)‖² = ∫₀¹ ∫ (∂_x ψ)² dν_t dt`
  have hNormSqDx {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      ‖(hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t))‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hAE : (fun p : ℝ × ℝ => ⟪((hMemLpDx hψ).toLp _ : ℝ × ℝ → ℝ) p, ((hMemLpDx hψ).toLp _ : ℝ × ℝ → ℝ) p⟫_ℝ) =ᵐ[μ]
        fun p => (deriv (ψ p.1) p.2) ^ 2 := by
      filter_upwards [(hMemLpDx hψ).coeFn_toLp] with p hp
      rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; rfl
    rw [integral_congr_ae hAE]
    exact integral_regularLimitSpaceTime_eq_interval hL hReg (F := fun t x => (deriv (ψ t) x) ^ 2) (hψ.hCont1.pow 2)
  -- Linear functional `Lfun ψ = ∫ ψ 1 dν_1 - ∫ ψ 0 dν_0 - ∫₀¹ ∫ ∂_t ψ dν_t dt`
  let Lfun (ψ : ℝ → ℝ → ℝ) : ℝ :=
    (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
    (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t))
  have hBB_eq {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      benamouBrenierDual ν ψ = Lfun ψ - (1 / 2 : ℝ) * ‖(hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t))‖ ^ 2 := by
    unfold benamouBrenierDual Lfun; rw [hNormSqDx hψ]
  -- Linearity of `Lfun` on `SmoothCompactTest`
  have hIntEnd (t : ℝ) {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) (u : UnitTime) :
      Integrable (ψ t) (ν u) := by
    haveI : IsFiniteMeasure (ν u) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨B, hB0, hB⟩ := hψ.uniform_bounds
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (integrable_const B).mono' (hψ.hCont0.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB t ht x).1)
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hψ.hCont0.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn (s := Icc (-hψ.R) hψ.R)
      refine (integrable_const (max C 0)).mono'
        (hψ.hCont0.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      by_cases hx : |x| ≤ hψ.R
      · exact (hC x (abs_le.mp hx)).trans (le_max_left _ 0)
      · rw [hψ.supp t x (lt_of_not_ge hx), norm_zero]; exact le_max_right _ _
  have hLfun_smul (c : ℝ) {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      Lfun (fun t x => c * ψ t x) = c * Lfun ψ := by
    dsimp only [Lfun]
    have hD (t x : ℝ) : deriv (fun s => c * ψ s x) t = c * deriv (fun s => ψ s x) t :=
      deriv_const_mul c ((hψ.hTimeCD x).differentiable (by norm_num) t)
    simp_rw [hD, integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hLfun_add {ψ₁ ψ₂ : ℝ → ℝ → ℝ} (h₁ : SmoothCompactTest ψ₁) (h₂ : SmoothCompactTest ψ₂) :
      Lfun (fun t x => ψ₁ t x + ψ₂ t x) = Lfun ψ₁ + Lfun ψ₂ := by
    dsimp only [Lfun]
    have hD (t x : ℝ) : deriv (fun s => ψ₁ s x + ψ₂ s x) t =
        deriv (fun s => ψ₁ s x) t + deriv (fun s => ψ₂ s x) t :=
      deriv_add ((h₁.hTimeCD x).differentiable (by norm_num) t) ((h₂.hTimeCD x).differentiable (by norm_num) t)
    have hInT (t : ℝ) : (∫ x, (deriv (fun s => ψ₁ s x) t + deriv (fun s => ψ₂ s x) t) ∂ν (clampUnitTime t)) =
        (∫ x, deriv (fun s => ψ₁ s x) t ∂ν (clampUnitTime t)) +
        (∫ x, deriv (fun s => ψ₂ s x) t ∂ν (clampUnitTime t)) := by
      haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨R_s, hRsPos, hSuppν⟩ := hReg.compactSupport
      have hIntDT {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) :
          Integrable (fun x => deriv (fun s => φ s x) t) (ν (clampUnitTime t)) := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hφ.hContT.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
        refine (integrable_const (max C 0)).mono'
          (hφ.hContT.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
        have hMem : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
        filter_upwards [hMem] with x hx; exact (hC x hx).trans (le_max_left _ 0)
      exact integral_add (hIntDT h₁) (hIntDT h₂)
    simp_rw [hD, hInT]
    have hC1 := continuous_integral_of_regularLimit hL hReg h₁.hContT
    have hC2 := continuous_integral_of_regularLimit hL hReg h₂.hContT
    rw [integral_add (hIntEnd 1 h₁ unitTimeOne) (hIntEnd 1 h₂ unitTimeOne),
      integral_add (hIntEnd 0 h₁ unitTimeZero) (hIntEnd 0 h₂ unitTimeZero),
      intervalIntegral.integral_add (hC1.intervalIntegrable 0 1) (hC2.intervalIntegrable 0 1)]
    ring
  -- Key quadratic optimization bound: `|Lfun ψ| ≤ √(2 K) * ‖toLp (D_x ψ)‖`!
  have hLfun_bound {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      |Lfun ψ| ≤ Real.sqrt (2 * K) * ‖(hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t))‖ := by
    let N : ℝ := ‖(hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t))‖
    have hN0 : 0 ≤ N := norm_nonneg _
    have hScale (c : ℝ) : c * Lfun ψ - (1 / 2 : ℝ) * c ^ 2 * N ^ 2 ≤ K := by
      have h1 := hBB _ (hψ.smul c)
      rw [hBB_eq (hψ.smul c), hLfun_smul c hψ] at h1
      have hNormEq : ‖(hMemLpDx (hψ.smul c)).toLp (Function.uncurry fun t => deriv (fun x => c * ψ t x))‖ ^ 2 = c ^ 2 * N ^ 2 := by
        rw [hNormSqDx (hψ.smul c)]
        have hD (t x : ℝ) : (deriv (fun y => c * ψ t y) x) ^ 2 = c ^ 2 * (deriv (ψ t) x) ^ 2 := by
          rw [deriv_const_mul c ((hψ.hSpaceCD t).differentiable (by norm_num) x)]; ring
        simp_rw [hD, integral_const_mul, intervalIntegral.integral_const_mul]
        rw [← hNormSqDx hψ]
      rw [hNormEq] at h1; linarith only [h1]
    by_cases hNZero : N = 0
    · have hZero : Lfun ψ = 0 := by
        by_contra hne
        have h1 := hScale ((K + 1) / Lfun ψ)
        rw [hNZero] at h1
        have hEq : (K + 1) / Lfun ψ * Lfun ψ - 1 / 2 * ((K + 1) / Lfun ψ) ^ 2 * 0 ^ 2 = K + 1 := by
          field_simp [hne]; ring
        linarith only [h1, hEq]
      change |Lfun ψ| ≤ Real.sqrt (2 * K) * N
      rw [hZero, abs_zero, hNZero, mul_zero]
    · have hNPos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNZero)
      have hOpt := hScale (Lfun ψ / N ^ 2)
      have hSq : (Lfun ψ) ^ 2 ≤ (Real.sqrt (2 * K) * N) ^ 2 := by
        have hEq : Lfun ψ / N ^ 2 * Lfun ψ - 1 / 2 * (Lfun ψ / N ^ 2) ^ 2 * N ^ 2 = (Lfun ψ) ^ 2 / (2 * N ^ 2) := by
          field_simp [hNPos.ne']; ring
        rw [hEq, div_le_iff₀ (by positivity)] at hOpt
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith only [hOpt]
      rw [← sq_abs (Lfun ψ)] at hSq
      exact le_of_sq_le_sq hSq (by positivity)
  -- Submodule `V` of `Lp ℝ 2 μ` spanned by spatial derivatives `D_x ψ` of `SmoothCompactTest ψ`
  let V : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {g : Lp ℝ 2 μ | ∃ (ψ : ℝ → ℝ → ℝ) (hψ : SmoothCompactTest ψ),
        g = (hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t))}
      zero_mem' := by
        have hZ : SmoothCompactTest (fun _ _ => (0 : ℝ)) :=
          smoothCompactTest_of_contDiffTop zero_lt_one contDiff_const fun _ _ _ => rfl
        refine ⟨fun _ _ => 0, hZ, ?_⟩
        apply Lp.ext
        filter_upwards [(hMemLpDx hZ).coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with p hp h0
        rw [hp, h0]; change (0 : ℝ) = deriv (fun _ => (0 : ℝ)) p.2; rw [deriv_const]
      add_mem' := by
        rintro g₁ g₂ ⟨ψ₁, h₁, rfl⟩ ⟨ψ₂, h₂, rfl⟩
        refine ⟨fun t x => ψ₁ t x + ψ₂ t x, h₁.add h₂, ?_⟩
        apply Lp.ext
        filter_upwards [Lp.coeFn_add ((hMemLpDx h₁).toLp _) ((hMemLpDx h₂).toLp _),
          (hMemLpDx h₁).coeFn_toLp, (hMemLpDx h₂).coeFn_toLp, (hMemLpDx (h₁.add h₂)).coeFn_toLp]
          with p hadd hp1 hp2 hp12
        rw [hadd, Pi.add_apply, hp1, hp2, hp12]
        change deriv (ψ₁ p.1) p.2 + deriv (ψ₂ p.1) p.2 = deriv (fun x => ψ₁ p.1 x + ψ₂ p.1 x) p.2
        exact (deriv_add ((h₁.hSpaceCD p.1).differentiable (by norm_num) p.2)
          ((h₂.hSpaceCD p.1).differentiable (by norm_num) p.2)).symm
      smul_mem' := by
        rintro c g ⟨ψ, hψ, rfl⟩
        refine ⟨fun t x => c * ψ t x, hψ.smul c, ?_⟩
        apply Lp.ext
        filter_upwards [Lp.coeFn_smul c ((hMemLpDx hψ).toLp _), (hMemLpDx hψ).coeFn_toLp,
          (hMemLpDx (hψ.smul c)).coeFn_toLp] with p hsm hp hpc
        rw [hsm, Pi.smul_apply, smul_eq_mul, hp, hpc]
        change c * deriv (ψ p.1) p.2 = deriv (fun x => c * ψ p.1 x) p.2
        exact (deriv_const_mul c ((hψ.hSpaceCD p.1).differentiable (by norm_num) p.2)).symm }
  -- Well-definedness of `Lfun` on `V`
  have hLfun_eq_of_toLp_eq {ψ₁ ψ₂ : ℝ → ℝ → ℝ} (h₁ : SmoothCompactTest ψ₁) (h₂ : SmoothCompactTest ψ₂)
      (hEq : (hMemLpDx h₁).toLp (Function.uncurry fun t => deriv (ψ₁ t)) =
             (hMemLpDx h₂).toLp (Function.uncurry fun t => deriv (ψ₂ t))) :
      Lfun ψ₁ = Lfun ψ₂ := by
    have hSub0 : (hMemLpDx (h₁.sub h₂)).toLp (Function.uncurry fun t => deriv (fun x => ψ₁ t x - ψ₂ t x)) = 0 := by
      apply Lp.ext
      have h12 : ((hMemLpDx h₁).toLp (Function.uncurry fun t => deriv (ψ₁ t)) : ℝ × ℝ → ℝ) =ᵐ[μ]
          ((hMemLpDx h₂).toLp (Function.uncurry fun t => deriv (ψ₂ t)) : ℝ × ℝ → ℝ) := by
        rw [hEq]
      filter_upwards [(hMemLpDx (h₁.sub h₂)).coeFn_toLp, (hMemLpDx h₁).coeFn_toLp,
        (hMemLpDx h₂).coeFn_toLp, h12, Lp.coeFn_zero ℝ 2 μ] with p hsub hp1 hp2 heq hz
      rw [hsub, hz]
      change deriv (fun x => ψ₁ p.1 x - ψ₂ p.1 x) p.2 = 0
      rw [deriv_fun_sub ((h₁.hSpaceCD p.1).differentiable (by norm_num) p.2)
        ((h₂.hSpaceCD p.1).differentiable (by norm_num) p.2)]
      have hEqVal : deriv (ψ₁ p.1) p.2 = deriv (ψ₂ p.1) p.2 := by
        have := heq; rw [hp1, hp2] at this; exact this
      linarith only [hEqVal]
    have hBnd := hLfun_bound (h₁.sub h₂)
    rw [hSub0, norm_zero, mul_zero] at hBnd
    have hZero : Lfun (fun t x => ψ₁ t x - ψ₂ t x) = 0 := abs_nonpos_iff.mp hBnd
    have hSubLin : Lfun (fun t x => ψ₁ t x - ψ₂ t x) = Lfun ψ₁ - Lfun ψ₂ := by
      have hEqS : (fun t x => ψ₁ t x - ψ₂ t x) = fun t x => ψ₁ t x + (-1 : ℝ) * ψ₂ t x := funext fun _ => funext fun _ => by ring
      rw [hEqS, hLfun_add h₁ (h₂.smul (-1)), hLfun_smul (-1) h₂]; ring
    linarith only [hZero, hSubLin]
  -- Construct continuous linear functional `ℓV : V →L[ℝ] ℝ` with `‖ℓV‖ ≤ √(2 K)`
  let ℓ₀Fun (v : V) : ℝ := Lfun (Classical.choose v.2)
  have hℓ₀_apply {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      ℓ₀Fun ⟨(hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t)), ⟨ψ, hψ, rfl⟩⟩ = Lfun ψ := by
    dsimp only [ℓ₀Fun]
    have hSpec := Classical.choose_spec (show ∃ (φ : ℝ → ℝ → ℝ) (hφ : SmoothCompactTest φ),
      (hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t)) =
      (hMemLpDx hφ).toLp (Function.uncurry fun t => deriv (φ t)) from ⟨ψ, hψ, rfl⟩)
    obtain ⟨hφ, hEq⟩ := hSpec
    exact hLfun_eq_of_toLp_eq hφ hψ hEq.symm
  let ℓ₀ : V →ₗ[ℝ] ℝ :=
    { toFun := ℓ₀Fun
      map_add' := fun v₁ v₂ => by
        obtain ⟨ψ₁, h₁, hv₁⟩ := v₁.2
        obtain ⟨ψ₂, h₂, hv₂⟩ := v₂.2
        have hv₁' : v₁ = ⟨(hMemLpDx h₁).toLp _, ⟨ψ₁, h₁, rfl⟩⟩ := Subtype.ext hv₁
        have hv₂' : v₂ = ⟨(hMemLpDx h₂).toLp _, ⟨ψ₂, h₂, rfl⟩⟩ := Subtype.ext hv₂
        have hSum : v₁ + v₂ = ⟨(hMemLpDx (h₁.add h₂)).toLp (Function.uncurry fun t => deriv (fun x => ψ₁ t x + ψ₂ t x)),
            ⟨fun t x => ψ₁ t x + ψ₂ t x, h₁.add h₂, rfl⟩⟩ := by
          apply Subtype.ext; change v₁.1 + v₂.1 = _; rw [hv₁, hv₂]
          apply Lp.ext
          filter_upwards [Lp.coeFn_add ((hMemLpDx h₁).toLp _) ((hMemLpDx h₂).toLp _),
            (hMemLpDx h₁).coeFn_toLp, (hMemLpDx h₂).coeFn_toLp, (hMemLpDx (h₁.add h₂)).coeFn_toLp]
            with p hadd hp1 hp2 hp12
          rw [hadd, Pi.add_apply, hp1, hp2, hp12]
          change deriv (ψ₁ p.1) p.2 + deriv (ψ₂ p.1) p.2 = deriv (fun x => ψ₁ p.1 x + ψ₂ p.1 x) p.2
          exact (deriv_add ((h₁.hSpaceCD p.1).differentiable (by norm_num) p.2)
            ((h₂.hSpaceCD p.1).differentiable (by norm_num) p.2)).symm
        rw [hSum, hv₁', hv₂', hℓ₀_apply (h₁.add h₂), hℓ₀_apply h₁, hℓ₀_apply h₂]
        exact hLfun_add h₁ h₂
      map_smul' := fun c v => by
        obtain ⟨ψ, hψ, hv⟩ := v.2
        have hv' : v = ⟨(hMemLpDx hψ).toLp _, ⟨ψ, hψ, rfl⟩⟩ := Subtype.ext hv
        have hSm : c • v = ⟨(hMemLpDx (hψ.smul c)).toLp (Function.uncurry fun t => deriv (fun x => c * ψ t x)),
            ⟨fun t x => c * ψ t x, hψ.smul c, rfl⟩⟩ := by
          apply Subtype.ext; change c • v.1 = _; rw [hv]
          apply Lp.ext
          filter_upwards [Lp.coeFn_smul c ((hMemLpDx hψ).toLp _), (hMemLpDx hψ).coeFn_toLp,
            (hMemLpDx (hψ.smul c)).coeFn_toLp] with p hsm hp hpc
          rw [hsm, Pi.smul_apply, smul_eq_mul, hp, hpc]
          change c * deriv (ψ p.1) p.2 = deriv (fun x => c * ψ p.1 x) p.2
          exact (deriv_const_mul c ((hψ.hSpaceCD p.1).differentiable (by norm_num) p.2)).symm
        rw [hSm, hv', hℓ₀_apply (hψ.smul c), hℓ₀_apply hψ, RingHom.id_apply, smul_eq_mul]
        exact hLfun_smul c hψ }
  let ℓV : V →L[ℝ] ℝ := ℓ₀.mkContinuous (Real.sqrt (2 * K)) fun v => by
    obtain ⟨ψ, hψ, hv⟩ := v.2
    have hv' : v = ⟨(hMemLpDx hψ).toLp _, ⟨ψ, hψ, rfl⟩⟩ := Subtype.ext hv
    rw [hv', LinearMap.coe_mk, AddHom.coe_mk, hℓ₀_apply hψ, Real.norm_eq_abs]
    exact hLfun_bound hψ
  have hℓV_norm : ‖ℓV‖ ≤ Real.sqrt (2 * K) := LinearMap.mkContinuous_norm_le ℓ₀ (Real.sqrt_nonneg _) _
  -- Extend `ℓV` continuously to `S := V.topologicalClosure` and apply Fréchet–Riesz!
  let S : Submodule ℝ (Lp ℝ 2 μ) := V.topologicalClosure
  haveI : CompleteSpace S := V.isClosed_topologicalClosure.completeSpace_coe
  let e : V →L[ℝ] S :=
    { toFun := fun v => ⟨v.1, subset_closure v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_subtype_val.subtype_mk _ }
  have hDenseE : DenseRange e := by
    rw [Metric.denseRange_iff]
    intro s r hr
    have hMem : s.1 ∈ closure (V : Set (Lp ℝ 2 μ)) := s.2
    obtain ⟨g, hgV, hDist⟩ := Metric.mem_closure_iff.mp hMem r hr
    exact ⟨⟨g, hgV⟩, by change dist s.1 g < r; exact hDist⟩
  have hBoundE : ∀ v : V, ‖v‖ ≤ (1 : ℝ≥0) * ‖e v‖ := fun v => by simp [e]
  let ℓS : S →L[ℝ] ℝ := ℓV.extend e
  have hℓS_norm : ‖ℓS‖ ≤ Real.sqrt (2 * K) := by
    have h1 := ContinuousLinearMap.opNorm_extend_le ℓV hDenseE hBoundE
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans hℓV_norm
  let uS : S := (InnerProductSpace.toDual ℝ S).symm ℓS
  let uLp : Lp ℝ 2 μ := uS.1
  have huLp_norm : ‖uLp‖ ≤ Real.sqrt (2 * K) := by
    have hEq : ‖uLp‖ = ‖uS‖ := rfl
    rw [hEq, LinearIsometryEquiv.norm_map]; exact hℓS_norm
  -- Pick a Borel-measurable representative `u_raw` of `uLp`!
  let u_raw : ℝ × ℝ → ℝ := (Lp.aestronglyMeasurable uLp).mk uLp
  have huMeas : Measurable u_raw := (Lp.aestronglyMeasurable uLp).stronglyMeasurable_mk.measurable
  have huAE : (uLp : ℝ × ℝ → ℝ) =ᵐ[μ] u_raw := (Lp.aestronglyMeasurable uLp).ae_eq_mk
  let u (t x : ℝ) : ℝ := u_raw (t, x)
  have hu2Int_μ : Integrable (fun p : ℝ × ℝ => (u p.1 p.2) ^ 2) μ := by
    have h1 : Integrable (fun p : ℝ × ℝ => ⟪(uLp : ℝ × ℝ → ℝ) p, (uLp : ℝ × ℝ → ℝ) p⟫_ℝ) μ :=
      L2.integrable_inner uLp uLp
    refine h1.congr (huAE.mono fun p hp => ?_)
    dsimp only [u]; rw [← hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hu2Int_prod : Integrable (fun p : ℝ × ℝ => (u p.1 p.2) ^ 2 * ρ p.1 p.2)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀ (f := fun p : ℝ × ℝ => Real.toNNReal (ρ p.1 p.2))
      (hρM.real_toNNReal).aemeasurable).mp hu2Int_μ
    refine h1.congr (ae_of_all _ fun p => ?_)
    change ((Real.toNNReal (ρ p.1 p.2) : ℝ≥0) : ℝ) * (u p.1 p.2) ^ 2 = (u p.1 p.2) ^ 2 * ρ p.1 p.2
    rw [Real.coe_toNNReal _ (hρNN p.1 p.2), mul_comm]
  have huKinLe : (1 / 2 : ℝ) * (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (u p.1 p.2) ^ 2 * ρ p.1 p.2) ≤ K := by
    have hEqInt : (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (u p.1 p.2) ^ 2 * ρ p.1 p.2) = ‖uLp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : (∫ p, ⟪(uLp : ℝ × ℝ → ℝ) p, (uLp : ℝ × ℝ → ℝ) p⟫_ℝ ∂μ) =
          ∫ p, (u p.1 p.2) ^ 2 ∂μ := integral_congr_ae (huAE.mono fun p hp => by
        dsimp only [u]; rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      rw [h1]
      unfold μ regularLimitSpaceTimeMeasure
      rw [integral_withDensity_eq_integral_toReal_smul hρM.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext p; rw [ENNReal.toReal_ofReal (hρNN p.1 p.2), smul_eq_mul, mul_comm]
    rw [hEqInt]
    have hSq : ‖uLp‖ ^ 2 ≤ (Real.sqrt (2 * K)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huLp_norm 2
    rw [Real.sq_sqrt (by linarith)] at hSq
    linarith only [hSq]
  refine ⟨hK0, u, huMeas, hu2Int_prod, huKinLe, fun ψ hψ => ?_⟩
  -- Weak continuity equation for every `SmoothCompactTest ψ`
  let v : V := ⟨(hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t)), ⟨ψ, hψ, rfl⟩⟩
  have hDualEq : Lfun ψ = ⟪uLp, (hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t))⟫_ℝ := by
    have h1 : Lfun ψ = ℓV v := (hℓ₀_apply hψ).symm
    have h2 : ℓV v = ℓS (e v) := (ContinuousLinearMap.extend_eq ℓV hDenseE (e.isUniformEmbedding_of_bound hBoundE).isUniformInducing v).symm
    have h3 : ℓS (e v) = ⟪uS, e v⟫_ℝ := (InnerProductSpace.toDual_symm_apply (x := e v) (y := ℓS)).symm
    rw [h1, h2, h3]; rfl
  -- Rewrite LHS `Lfun ψ` in terms of `ρ₀, ρ₁, ρ`
  have hLHS : Lfun ψ = (∫ x : ℝ, ψ 1 x * ρ₁ x) - (∫ x : ℝ, ψ 0 x * ρ₀ x) -
      (∫ t in (0 : ℝ)..1, ∫ x : ℝ, deriv (fun s => ψ s x) t * ρ t x) := by
    dsimp only [Lfun]
    have h1 : (∫ x, ψ 1 x ∂ν unitTimeOne) = ∫ x : ℝ, ψ 1 x * ρ₁ x := by
      rw [hρ₁WD, integral_withDensity_eq_integral_toReal_smul hρ₁M.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext x; rw [ENNReal.toReal_ofReal (hρ₁Bnd x).1, smul_eq_mul, mul_comm]
    have h0 : (∫ x, ψ 0 x ∂ν unitTimeZero) = ∫ x : ℝ, ψ 0 x * ρ₀ x := by
      rw [hρ₀WD, integral_withDensity_eq_integral_toReal_smul hρ₀M.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext x; rw [ENNReal.toReal_ofReal (hρ₀Bnd x).1, smul_eq_mul, mul_comm]
    have hMid : (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) =
        ∫ t in (0 : ℝ)..1, ∫ x : ℝ, deriv (fun s => ψ s x) t * ρ t x := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hρMt : Measurable (fun x : ℝ => regularLimitDensity ν t x) :=
        hρM.comp (measurable_const.prodMk measurable_id)
      rw [(hρWD t ht).2, integral_withDensity_eq_integral_toReal_smul hρMt.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext x; rw [ENNReal.toReal_ofReal (hρNN t x), smul_eq_mul, mul_comm]
    rw [h1, h0, hMid]
  -- Rewrite RHS `⟪uLp, toLp (D_x ψ)⟫` as `∫_{(0,1)×ℝ} ∂_x ψ * (u * ρ)`
  have hRHS : ⟪uLp, (hMemLpDx hψ).toLp (Function.uncurry fun t => deriv (ψ t))⟫_ℝ =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), deriv (ψ p.1) p.2 * (u p.1 p.2 * ρ p.1 p.2) := by
    rw [L2.inner_def]
    have hAE : (fun p : ℝ × ℝ => ⟪(uLp : ℝ × ℝ → ℝ) p, ((hMemLpDx hψ).toLp _ : ℝ × ℝ → ℝ) p⟫_ℝ) =ᵐ[μ]
        fun p => deriv (ψ p.1) p.2 * u p.1 p.2 := by
      filter_upwards [huAE, (hMemLpDx hψ).coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2]; change deriv (ψ p.1) p.2 * u p.1 p.2 = _; rfl
    rw [integral_congr_ae hAE]
    unfold μ regularLimitSpaceTimeMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hρM.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext p; rw [ENNReal.toReal_ofReal (hρNN p.1 p.2), smul_eq_mul]; ring
  rw [← hLHS, hDualEq, hRHS]

/-! ### Part 2: 1D `L¹` Mollifier Convergence and Tail Approximation Helpers -/

/-- Uniform `L¹` closeness of nonnegative densities implies `TallTailApprox` of their tails. -/
theorem density_tallTailApprox_of_l1_le {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hfNN : ∀ x, 0 ≤ f x) (hgNN : ∀ x, 0 ≤ g x)
    (hfInt : Integrable f volume) (hgInt : Integrable g volume)
    (hL1 : (∫ x : ℝ, |f x - g x|) ≤ δ) :
    TallTailApprox δ (fun z => ∫ x in Ici z, f x) (fun z => ∫ x in Ici z, g x) := by
  intro z
  have hDiff (w : ℝ) : |(∫ x in Ici w, f x) - (∫ x in Ici w, g x)| ≤ δ := by
    rw [← integral_sub hfInt.integrableOn hgInt.integrableOn]
    calc |∫ x in Ici w, (f x - g x)|
        ≤ ∫ x in Ici w, |f x - g x| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ici w)) (fun x => f x - g x)
      _ ≤ ∫ x : ℝ, |f x - g x| := setIntegral_le_integral (hfInt.sub hgInt).abs (ae_of_all _ fun _ => abs_nonneg _)
      _ ≤ δ := hL1
  have hAntiG : Antitone (fun w : ℝ => ∫ x in Ici w, g x) := fun w₁ w₂ hw =>
    setIntegral_mono_set hgInt.integrableOn (ae_of_all _ hgNN) (Eventually.of_forall (Ici_subset_Ici.mpr hw))
  have h1 := (abs_le.mp (hDiff z)).1
  have h2 := (abs_le.mp (hDiff z)).2
  have hMono1 : (∫ x in Ici (z + δ), g x) ≤ ∫ x in Ici z, g x := hAntiG (by linarith)
  have hMono2 : (∫ x in Ici z, g x) ≤ ∫ x in Ici (z - δ), g x := hAntiG (by linarith)
  exact ⟨by linarith only [h1, hMono1], by linarith only [h2, hMono2]⟩

/-- Young's `L¹` inequality for 1D symmetric mollification: `∫ |η_a ⋆ f| ≤ ∫ |f|`. -/
theorem moll1D_l1_contraction {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun x : ℝ => ∫ y : ℝ, symmMoll1D a ha (x - y) * f y) volume ∧
    (∫ x : ℝ, |∫ y : ℝ, symmMoll1D a ha (x - y) * f y|) ≤ ∫ y : ℝ, |f y| := by
  obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props ha
  have hηInt : Integrable (symmMoll1D a ha) volume :=
    integrable_of_continuous_supp ha.le hηCD.continuous fun s hs => hηSupp s hs.le
  -- Product integrability of `(x, y) ↦ η_a(x - y) * f(y)` via shear change of variables!
  have hProdAbs : Integrable (fun p : ℝ × ℝ => symmMoll1D a ha (p.1 - p.2) * |f p.2|) (volume.prod volume) := by
    have hMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => symmMoll1D a ha (p.1 - p.2) * |f p.2|) (volume.prod volume) :=
      (hηCD.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        hf.abs.aestronglyMeasurable.comp_snd
    refine (integrable_prod_iff' hMeas).mpr ⟨ae_of_all _ fun y => by dsimp only; exact (hηInt.comp_sub_right y).mul_const _, ?_⟩
    have hEq (y : ℝ) : (∫ x : ℝ, ‖symmMoll1D a ha (x - y) * |f y|‖) = |f y| := by
      have h1 : (fun x : ℝ => ‖symmMoll1D a ha (x - y) * |f y|‖) = fun x => symmMoll1D a ha (x - y) * |f y| :=
        funext fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hηNN _) (abs_nonneg _))]
      rw [h1, integral_mul_const, integral_sub_right_eq_self (symmMoll1D a ha) y, hηInt1, one_mul]
    simp_rw [hEq]; exact hf.abs
  have hProd : Integrable (fun p : ℝ × ℝ => symmMoll1D a ha (p.1 - p.2) * f p.2) (volume.prod volume) := by
    refine hProdAbs.mono' ((hηCD.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN _)]
  refine ⟨hProd.integral_prod_left, ?_⟩
  calc (∫ x : ℝ, |∫ y : ℝ, symmMoll1D a ha (x - y) * f y|)
      ≤ ∫ x : ℝ, ∫ y : ℝ, symmMoll1D a ha (x - y) * |f y| := by
        refine integral_mono hProd.integral_prod_left.abs hProdAbs.integral_prod_left fun x => ?_
        calc |∫ y : ℝ, symmMoll1D a ha (x - y) * f y|
            ≤ ∫ y : ℝ, |symmMoll1D a ha (x - y) * f y| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => symmMoll1D a ha (x - y) * f y)
          _ = ∫ y : ℝ, symmMoll1D a ha (x - y) * |f y| := by
              congr 1; funext y; rw [abs_mul, abs_of_nonneg (hηNN _)]
    _ = ∫ y : ℝ, ∫ x : ℝ, symmMoll1D a ha (x - y) * |f y| :=
        integral_integral_swap (f := fun x y => symmMoll1D a ha (x - y) * |f y|) hProdAbs
    _ = ∫ y : ℝ, |f y| := by
        congr 1; funext y
        rw [integral_mul_const, integral_sub_right_eq_self (symmMoll1D a ha) y, hηInt1, one_mul]

/-- 1D `L¹` convergence of symmetric mollification `‖η_a ⋆ f - f‖₁ → 0` as `a → 0⁺` for any `f ∈ L¹(ℝ)`. -/
theorem moll1D_l1_tendsto {f : ℝ → ℝ} (hf : Integrable f volume) {η : ℝ} (hη : 0 < η) :
    ∃ a₀ > (0 : ℝ), ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ →
      (∫ x : ℝ, |(∫ y : ℝ, symmMoll1D a ha (x - y) * f y) - f x|) ≤ η := by
  have hMem1 : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  obtain ⟨g, hgComp, hgDist, hgCont, _⟩ :=
    hMem1.exists_hasCompactSupport_eLpNorm_sub_le (by simp) (ENNReal.ofReal_pos.mpr (show 0 < η / 3 by positivity)).ne'
  have hgInt : Integrable g volume := hgCont.integrable_of_hasCompactSupport hgComp
  have hL1fg : (∫ x : ℝ, |f x - g x|) ≤ η / 3 := by
    have hEq : eLpNorm (f - g) 1 volume = ENNReal.ofReal (∫ x : ℝ, |f x - g x|) := by
      rw [eLpNorm_one_eq_lintegral_enorm (hf.sub hgInt).aestronglyMeasurable]
      simp_rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs]
      exact (ofReal_integral_eq_lintegral_ofReal (hf.sub hgInt).abs (ae_of_all _ fun _ => abs_nonneg _)).symm
    rw [hEq] at hgDist
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hgDist
  obtain ⟨Rg, hRg⟩ := hgComp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max Rg 0 + 2
  have hRPos : 0 < R := by dsimp only [R]; linarith [le_max_right Rg 0]
  have hgSupp (x : ℝ) (hx : max Rg 0 < |x|) : g x = 0 := by
    by_contra hne
    have hMem : x ∈ Metric.closedBall (0 : ℝ) Rg := hRg (subset_tsupport g hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hMem
    linarith [le_max_left Rg 0]
  have hUC := hgComp.uniformContinuous_of_continuous hgCont
  obtain ⟨δ, hδPos, hδ⟩ := Metric.uniformContinuous_iff.mp hUC (η / (6 * R)) (by positivity)
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδPos) zero_lt_one, fun {a} ha haLe => ?_⟩
  obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props ha
  have ha1 : a ≤ 1 := haLe.trans (min_le_right _ _)
  have haδ : a < δ := (haLe.trans (min_le_left _ _)).trans_lt (half_lt_self hδPos)
  have hηInt : Integrable (symmMoll1D a ha) volume :=
    integrable_of_continuous_supp ha.le hηCD.continuous fun s hs => hηSupp s hs.le
  -- Split `(η_a ⋆ f - f) = η_a ⋆ (f - g) + (η_a ⋆ g - g) + (g - f)`
  have hMg : (∫ x : ℝ, |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x|) ≤ η / 3 := by
    have hIntDiff : Integrable (fun x : ℝ => (∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x) volume :=
      (moll1D_l1_contraction ha hgInt).1.sub hgInt
    have hPt (x : ℝ) : |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x| ≤
        (Icc (-R) R).indicator (fun _ => η / (6 * R)) x := by
      have hShift1 : (∫ y : ℝ, symmMoll1D a ha (x - y)) = 1 := by
        rw [integral_sub_left_eq_self (symmMoll1D a ha) volume x, hηInt1]
      have hIntG : Integrable (fun y : ℝ => symmMoll1D a ha (x - y) * g y) volume := by
        obtain ⟨Bg, hBg⟩ := hgComp.exists_bound_of_continuous hgCont
        refine ((hηInt.comp_sub_left x).const_mul (max Bg 0)).mono'
          ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul hgCont).aestronglyMeasurable
          (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN _)]
            have h1 := (hBg y).trans (le_max_left _ 0); rw [Real.norm_eq_abs] at h1
            calc symmMoll1D a ha (x - y) * |g y| ≤ symmMoll1D a ha (x - y) * max Bg 0 :=
                  mul_le_mul_of_nonneg_left h1 (hηNN _)
              _ = max Bg 0 * symmMoll1D a ha (x - y) := mul_comm _ _)
      have hSubEq : (∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x =
          ∫ y : ℝ, symmMoll1D a ha (x - y) * (g y - g x) := by
        have hC : g x = ∫ y : ℝ, symmMoll1D a ha (x - y) * g x := by
          rw [integral_mul_const, hShift1, one_mul]
        conv_lhs => rw [hC]
        rw [← integral_sub hIntG ((hηInt.comp_sub_left x).mul_const (g x))]
        congr 1; funext y; ring
      rw [hSubEq]
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx]
        have hIntS : Integrable (fun y : ℝ => symmMoll1D a ha (x - y) * (g y - g x)) volume := by
          have hEq : (fun y => symmMoll1D a ha (x - y) * (g y - g x)) =
              fun y => symmMoll1D a ha (x - y) * g y - symmMoll1D a ha (x - y) * g x := funext fun _ => by ring
          rw [hEq]; exact hIntG.sub ((hηInt.comp_sub_left x).mul_const _)
        calc |∫ y : ℝ, symmMoll1D a ha (x - y) * (g y - g x)|
            ≤ ∫ y : ℝ, |symmMoll1D a ha (x - y) * (g y - g x)| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => symmMoll1D a ha (x - y) * (g y - g x))
          _ ≤ ∫ y : ℝ, symmMoll1D a ha (x - y) * (η / (6 * R)) := by
              refine integral_mono hIntS.abs ((hηInt.comp_sub_left x).mul_const _) fun y => ?_
              rw [abs_mul, abs_of_nonneg (hηNN _)]
              by_cases hxy : |x - y| < a
              · have hD : dist y x < δ := by rw [Real.dist_eq, abs_sub_comm]; exact hxy.trans haδ
                have hCl := hδ hD; rw [Real.dist_eq] at hCl
                exact mul_le_mul_of_nonneg_left hCl.le (hηNN _)
              · rw [hηSupp (x - y) (le_of_not_gt hxy), zero_mul, zero_mul]
          _ = η / (6 * R) := by rw [integral_mul_const, hShift1, one_mul]
      · rw [indicator_of_notMem hx]
        have hxOut : R < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
          rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
        have hGx0 : g x = 0 := hgSupp x (by dsimp only [R] at hxOut; linarith)
        have hZero : (∫ y : ℝ, symmMoll1D a ha (x - y) * (g y - g x)) = 0 := by
          refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
          dsimp only
          by_cases hxy : |x - y| < a
          · have hyOut : max Rg 0 < |y| := by
              have := abs_sub_abs_le_abs_sub x y; dsimp only [R] at hxOut; linarith
            rw [hGx0, hgSupp y hyOut, sub_zero, mul_zero]; rfl
          · rw [hηSupp (x - y) (le_of_not_gt hxy), zero_mul]; rfl
        rw [hZero, abs_zero]
    calc (∫ x : ℝ, |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x|)
        ≤ ∫ x : ℝ, (Icc (-R) R).indicator (fun _ => η / (6 * R)) x :=
          integral_mono hIntDiff.abs ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc) hPt
      _ = (2 * R) * (η / (6 * R)) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith)]; ring
      _ = η / 3 := by field_simp [hRPos.ne']; ring
  have hIntMfg := moll1D_l1_contraction ha (hf.sub hgInt)
  have hIntMf := (moll1D_l1_contraction ha hf).1
  have hIntMg := (moll1D_l1_contraction ha hgInt).1
  have hSplitAE (x : ℝ) : |(∫ y : ℝ, symmMoll1D a ha (x - y) * f y) - f x| ≤
      |∫ y : ℝ, symmMoll1D a ha (x - y) * (f y - g y)| +
      |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x| + |f x - g x| := by
    have hInF : Integrable (fun y : ℝ => symmMoll1D a ha (x - y) * f y) volume := by
      obtain ⟨Bη, hBη⟩ := (isCompact_Icc.exists_bound_of_continuousOn hηCD.continuous.continuousOn (s := Icc (-a) a))
      refine (hf.abs.const_mul (max Bη 0)).mono'
        ((hηCD.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN _)]
      by_cases hxy : |x - y| ≤ a
      · have h1 := (hBη (x - y) (abs_le.mp hxy)).trans (le_max_left _ 0); rw [Real.norm_eq_abs, abs_of_nonneg (hηNN _)] at h1
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      · rw [hηSupp (x - y) (lt_of_not_ge hxy).le, zero_mul]; exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hInG : Integrable (fun y : ℝ => symmMoll1D a ha (x - y) * g y) volume := by
      obtain ⟨Bη, hBη⟩ := (isCompact_Icc.exists_bound_of_continuousOn hηCD.continuous.continuousOn (s := Icc (-a) a))
      refine (hgInt.abs.const_mul (max Bη 0)).mono'
        ((hηCD.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hgInt.aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN _)]
      by_cases hxy : |x - y| ≤ a
      · have h1 := (hBη (x - y) (abs_le.mp hxy)).trans (le_max_left _ 0); rw [Real.norm_eq_abs, abs_of_nonneg (hηNN _)] at h1
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      · rw [hηSupp (x - y) (lt_of_not_ge hxy).le, zero_mul]; exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hSub : (∫ y : ℝ, symmMoll1D a ha (x - y) * (f y - g y)) =
        (∫ y : ℝ, symmMoll1D a ha (x - y) * f y) - (∫ y : ℝ, symmMoll1D a ha (x - y) * g y) := by
      rw [← integral_sub hInF hInG]; congr 1; funext y; ring
    have hEq : (∫ y : ℝ, symmMoll1D a ha (x - y) * f y) - f x =
        ((∫ y : ℝ, symmMoll1D a ha (x - y) * (f y - g y)) +
         ((∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x)) - (f x - g x) := by rw [hSub]; ring
    rw [hEq]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hSumInt : Integrable (fun x : ℝ =>
      |∫ y : ℝ, symmMoll1D a ha (x - y) * (f y - g y)| +
      |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x| + |f x - g x|) volume :=
    (hIntMfg.1.abs.add (hIntMg.sub hgInt).abs).add (hf.sub hgInt).abs
  have hInt12 : Integrable (fun x : ℝ =>
      |∫ y : ℝ, symmMoll1D a ha (x - y) * (f y - g y)| +
      |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x|) volume :=
    hIntMfg.1.abs.add (hIntMg.sub hgInt).abs
  calc (∫ x : ℝ, |(∫ y : ℝ, symmMoll1D a ha (x - y) * f y) - f x|)
      ≤ ∫ x : ℝ, (|∫ y : ℝ, symmMoll1D a ha (x - y) * (f y - g y)| +
          |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x| + |f x - g x|) :=
        integral_mono (hIntMf.sub hf).abs hSumInt hSplitAE
    _ = (∫ x : ℝ, |∫ y : ℝ, symmMoll1D a ha (x - y) * (f y - g y)|) +
        (∫ x : ℝ, |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x|) +
        (∫ x : ℝ, |f x - g x|) := by
        have hI1 : Integrable (fun x : ℝ => |∫ y : ℝ, symmMoll1D a ha (x - y) * (f y - g y)|) volume := hIntMfg.1.abs
        have hI2 : Integrable (fun x : ℝ => |(∫ y : ℝ, symmMoll1D a ha (x - y) * g y) - g x|) volume := (hIntMg.sub hgInt).abs
        have hI3 : Integrable (fun x : ℝ => |f x - g x|) volume := (hf.sub hgInt).abs
        rw [integral_add hInt12 hI3, integral_add hI1 hI2]
    _ ≤ (∫ y : ℝ, |f y - g y|) + η / 3 + η / 3 := add_le_add (add_le_add hIntMfg.2 hMg) hL1fg
    _ ≤ η := by linarith only [hL1fg]

/-! ### Part 3: Time-Collar Extension, 2D Mollification, and Smooth Positive Floor -/

/-- Smooth radial probability bump supported in `[-(R + 3), R + 3]` and strictly positive on
`(-(R + 3), R + 3)` (in particular on `[-(R + 2), R + 2]`). -/
private def floorBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) :=
  { rIn := R + 2
    rOut := R + 3
    rIn_pos := by linarith
    rIn_lt_rOut := by linarith }

/-- Smooth radial indicator cutoff `χ` equal to `1` on `[-(R + 1), R + 1]` and `0` outside
`(-(R + 2), R + 2)`. -/
private def innerCutoffBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) :=
  { rIn := R + 1
    rOut := R + 2
    rIn_pos := by linarith
    rIn_lt_rOut := by linarith }

set_option maxHeartbeats 3200000 in
/-- Core construction of a `SmoothHydroFlow M (max (max R_s R_end) 1 + 4)` for given parameters
`h ∈ (0, 1/8)`, `a ∈ (0, 1/2)`, `σ ∈ (0, 1/2)`, together with exact endpoint formulas and
explicit kinetic & cubic energy bounds. -/
private theorem buildSmoothApproxFlow {L K B_end R_end : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} {ρ₀ ρ₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    (hK0 : 0 ≤ K) (hBend : 0 ≤ B_end) (hRend : 0 ≤ R_end)
    (hρ₀M : Measurable ρ₀) (hρ₁M : Measurable ρ₁)
    (hρ₀WD : ν unitTimeZero = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)))
    (hρ₁WD : ν unitTimeOne = volume.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hρ₀Bnd : ∀ x, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ B_end) (hρ₁Bnd : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ B_end)
    (hρ₀Supp : ∀ x, R_end < |x| → ρ₀ x = 0) (hρ₁Supp : ∀ x, R_end < |x| → ρ₁ x = 0)
    (hCubeInt : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (huMeas : Measurable (Function.uncurry u))
    (hu2Int : Integrable (fun p : ℝ × ℝ => (u p.1 p.2) ^ 2 * regularLimitDensity ν p.1 p.2)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (huKinLe : (1 / 2 : ℝ) * (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (u p.1 p.2) ^ 2 * regularLimitDensity ν p.1 p.2) ≤ K)
    (hWeakCont : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ →
      (∫ x : ℝ, ψ 1 x * ρ₁ x) - (∫ x : ℝ, ψ 0 x * ρ₀ x) -
        (∫ t in (0 : ℝ)..1, ∫ x : ℝ, deriv (fun s => ψ s x) t * regularLimitDensity ν t x) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        deriv (ψ p.1) p.2 * (u p.1 p.2 * regularLimitDensity ν p.1 p.2))
    {R_base : ℝ} (hRb1 : 1 ≤ R_base)
    (hRb_end : R_end ≤ R_base)
    (hRb_ρ : ∀ t x, R_base < |x| → regularLimitDensity ν t x = 0)
    {h a σ : ℝ} (hh0 : 0 < h) (hh8 : h < 1 / 8)
    (ha0 : 0 < a) (ha2 : a < 1 / 2)
    (hσ0 : 0 < σ) (hσ2 : σ < 1 / 2) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    let R₀ : ℝ := R_base + 4
    let b_floor : ℝ → ℝ := (floorBump R_base (by linarith)).normed volume
    ∃ flow : SmoothHydroFlow M R₀,
      (∀ x : ℝ, flow.ρ 0 x = (1 - σ) * (∫ y : ℝ, symmMoll1D a ha0 (x - y) * ρ₀ y) + σ * M * b_floor x) ∧
      (∀ x : ℝ, flow.ρ 1 x = (1 - σ) * (∫ y : ℝ, symmMoll1D a ha0 (x - y) * ρ₁ y) + σ * M * b_floor x) ∧
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (flow.u t x) ^ 2 * flow.ρ t x) ≤ (1 - 4 * h)⁻¹ * K ∧
      (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (flow.ρ t x) ^ 3) ≤
        (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν t x) ^ 3) +
        5 * h * B_end ^ 2 * M + σ * M ^ 3 * (∫ x : ℝ, (b_floor x) ^ 3) := by
  intro M R₀ b_floor
  let ρ := regularLimitDensity ν
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  have hRbPos : 0 < R_base := by linarith
  have hR₀1 : 1 ≤ R₀ := by dsimp only [R₀]; linarith
  obtain ⟨hρMeas, hρNN, _, _, hρWD⟩ := regularLimitDensity_props hL hReg
  -- Integrability and mass of `ρ₀, ρ₁`
  have hEndInt {f : ℝ → ℝ} (hfM : Measurable f) (hfB : ∀ x, 0 ≤ f x ∧ f x ≤ B_end)
      (hfS : ∀ x, R_end < |x| → f x = 0) : Integrable f volume := by
    refine ((integrableOn_const (C := B_end) (s := Icc (-R_end) R_end) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
      hfM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfB x).1]
    by_cases hx : x ∈ Icc (-R_end) R_end
    · rw [indicator_of_mem hx]; exact (hfB x).2
    · rw [indicator_of_notMem hx]
      have hOut : R_end < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
        rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
      rw [hfS x hOut]
  have hρ₀Int : Integrable ρ₀ volume := hEndInt hρ₀M hρ₀Bnd hρ₀Supp
  have hρ₁Int : Integrable ρ₁ volume := hEndInt hρ₁M hρ₁Bnd hρ₁Supp
  have hρ₀Mass : (∫ x : ℝ, ρ₀ x) = M := by
    have hTot := hReg.total unitTimeZero
    rw [hρ₀WD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ₀Int (ae_of_all _ fun x => (hρ₀Bnd x).1)] at hTot
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (hρ₀Bnd x).1) hM0.le).mp hTot
  have hρ₁Mass : (∫ x : ℝ, ρ₁ x) = M := by
    have hTot := hReg.total unitTimeOne
    rw [hρ₁WD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ₁Int (ae_of_all _ fun x => (hρ₁Bnd x).1)] at hTot
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (hρ₁Bnd x).1) hM0.le).mp hTot
  have hρMass (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : (∫ x : ℝ, ρ s x) = M := by
    have hTot := hReg.total (clampUnitTime s)
    rw [(hρWD s hs).2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hρWD s hs).1 (ae_of_all _ fun x => hρNN s x)] at hTot
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hρNN s)) hM0.le).mp hTot
  -- Step 1: Time-collar extension `(ρ_ext, m_ext, k_ext)` on `ℝ × ℝ`
  let α : ℝ := 1 - 4 * h
  have hαPos : 0 < α := by dsimp only [α]; linarith
  have hαLe1 : α ≤ 1 := by dsimp only [α]; linarith
  let τ (t : ℝ) : ℝ := (t - 2 * h) / α
  let ρ_ext (t x : ℝ) : ℝ :=
    if t ≤ 2 * h then ρ₀ x else if t < 1 - 2 * h then ρ (τ t) x else ρ₁ x
  let m_ext (t x : ℝ) : ℝ :=
    if 2 * h < t ∧ t < 1 - 2 * h then α⁻¹ * (u (τ t) x * ρ (τ t) x) else 0
  let k_ext (t x : ℝ) : ℝ :=
    if 2 * h < t ∧ t < 1 - 2 * h then α⁻¹ ^ 2 * ((u (τ t) x) ^ 2 * ρ (τ t) x) else 0
  have hτMem (t : ℝ) (ht : 2 * h < t ∧ t < 1 - 2 * h) : τ t ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [τ, α]
    exact ⟨div_pos (by linarith [ht.1]) hαPos, (div_lt_one hαPos).mpr (by linarith [ht.2])⟩
  have hρExtNN (t x : ℝ) : 0 ≤ ρ_ext t x := by
    dsimp only [ρ_ext]; split_ifs
    · exact (hρ₀Bnd x).1
    · exact hρNN _ x
    · exact (hρ₁Bnd x).1
  have hkExtNN (t x : ℝ) : 0 ≤ k_ext t x := by
    dsimp only [k_ext]; split_ifs
    · exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hρNN _ x))
    · exact le_rfl
  have hρExtSupp (t x : ℝ) (hx : R_base < |x|) : ρ_ext t x = 0 := by
    dsimp only [ρ_ext]; split_ifs
    · exact hρ₀Supp x (lt_of_le_of_lt hRb_end hx)
    · exact hRb_ρ _ x hx
    · exact hρ₁Supp x (lt_of_le_of_lt hRb_end hx)
  have hmExtSupp (t x : ℝ) (hx : R_base < |x|) : m_ext t x = 0 := by
    dsimp only [m_ext, ρ]; split_ifs
    · rw [hRb_ρ _ x hx, mul_zero, mul_zero]
    · rfl
  have hρExtMass (t : ℝ) : (∫ x : ℝ, ρ_ext t x) = M := by
    dsimp only [ρ_ext]; split_ifs with h1 h2
    · exact hρ₀Mass
    · exact hρMass (τ t) (hτMem t ⟨lt_of_not_ge h1, h2⟩)
    · exact hρ₁Mass
  have hQuadExt (c t x : ℝ) : 0 ≤ c ^ 2 * ρ_ext t x - 2 * c * m_ext t x + k_ext t x := by
    dsimp only [ρ_ext, m_ext, k_ext]
    by_cases h1 : t ≤ 2 * h
    · have hNot : ¬ (2 * h < t ∧ t < 1 - 2 * h) := fun h => not_lt_of_ge h1 h.1
      rw [if_pos h1, if_neg hNot, if_neg hNot]
      nlinarith [sq_nonneg c, (hρ₀Bnd x).1]
    · by_cases h2 : t < 1 - 2 * h
      · have hIn : 2 * h < t ∧ t < 1 - 2 * h := ⟨lt_of_not_ge h1, h2⟩
        rw [if_neg h1, if_pos h2, if_pos hIn, if_pos hIn]
        have hEq : c ^ 2 * ρ (τ t) x - 2 * c * (α⁻¹ * (u (τ t) x * ρ (τ t) x)) +
            α⁻¹ ^ 2 * ((u (τ t) x) ^ 2 * ρ (τ t) x) =
            (c - α⁻¹ * u (τ t) x) ^ 2 * ρ (τ t) x := by ring
        rw [hEq]; exact mul_nonneg (sq_nonneg _) (hρNN _ x)
      · have hNot : ¬ (2 * h < t ∧ t < 1 - 2 * h) := fun h => h2 h.2
        rw [if_neg h1, if_neg h2, if_neg hNot, if_neg hNot]
        nlinarith [sq_nonneg c, (hρ₁Bnd x).1]
  -- Measurability & local/global integrability of `ρ_ext, m_ext, k_ext`
  have hτMeas : Measurable (fun p : ℝ × ℝ => (τ p.1, p.2)) :=
    ((measurable_fst.sub measurable_const).div_const α).prodMk measurable_snd
  have hρExtMeas : Measurable (Function.uncurry ρ_ext) := by
    have hEq : Function.uncurry ρ_ext = fun p : ℝ × ℝ =>
        if p.1 ≤ 2 * h then ρ₀ p.2 else if p.1 < 1 - 2 * h then ρ (τ p.1) p.2 else ρ₁ p.2 := rfl
    rw [hEq]
    exact Measurable.ite (measurableSet_Iic.preimage measurable_fst) (hρ₀M.comp measurable_snd)
      (Measurable.ite (measurableSet_Iio.preimage measurable_fst) (hρMeas.comp hτMeas) (hρ₁M.comp measurable_snd))
  have hmExtMeas : Measurable (Function.uncurry m_ext) := by
    have hEq : Function.uncurry m_ext = fun p : ℝ × ℝ =>
        if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then α⁻¹ * (u (τ p.1) p.2 * ρ (τ p.1) p.2) else 0 := rfl
    rw [hEq]
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
      (measurable_const.mul ((huMeas.comp hτMeas).mul (hρMeas.comp hτMeas))) measurable_const
  have hkExtMeas : Measurable (Function.uncurry k_ext) := by
    have hEq : Function.uncurry k_ext = fun p : ℝ × ℝ =>
        if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then α⁻¹ ^ 2 * ((u (τ p.1) p.2) ^ 2 * ρ (τ p.1) p.2) else 0 := rfl
    rw [hEq]
    have hK : Measurable (fun p : ℝ × ℝ => (u (τ p.1) p.2) ^ 2 * ρ (τ p.1) p.2) :=
      ((huMeas.comp hτMeas).pow_const 2).mul (hρMeas.comp hτMeas)
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst) (hK.const_mul (α⁻¹ ^ 2)) measurable_const
  -- Affine time-change helper on `(2h, 1-2h) × ℝ` ↔ `(0, 1) × ℝ` for measurable `F`
  have hAffChange {F : ℝ × ℝ → ℝ} (hFM : Measurable F)
      (hFInt : Integrable F (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) :
      Integrable (fun p : ℝ × ℝ => if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then F (τ p.1, p.2) else 0) volume ∧
      (∫ p : ℝ × ℝ, (if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then F (τ p.1, p.2) else 0)) =
        α * ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), F p := by
    let G (s x : ℝ) : ℝ := if s ∈ Ioo (0 : ℝ) 1 then F (s, x) else 0
    have hGEqInd : Function.uncurry G = (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator F := by
      funext ⟨s, x⟩; change (if s ∈ Ioo (0 : ℝ) 1 then F (s, x) else 0) = _
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · rw [if_pos hs, indicator_of_mem (show (s, x) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ _⟩)]
      · have hOut : (s, x) ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => hs hp.1
        rw [if_neg hs, indicator_of_notMem hOut]
    have hGInt : Integrable (Function.uncurry G) (volume.prod volume) := by
      rw [hGEqInd, ← Measure.volume_eq_prod]
      exact IntegrableOn.integrable_indicator hFInt (measurableSet_Ioo.prod MeasurableSet.univ)
    have hEqAff : (fun p : ℝ × ℝ => if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then F (τ p.1, p.2) else 0) =
        fun p => G (τ p.1) p.2 := by
      funext ⟨t, x⟩; dsimp only [G]
      have hIff : t ∈ Ioo (2 * h) (1 - 2 * h) ↔ τ t ∈ Ioo (0 : ℝ) 1 := by
        dsimp only [τ, α]; simp only [mem_Ioo]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨div_pos (by linarith) hαPos, (div_lt_one hαPos).mpr (by linarith)⟩
        · intro ⟨h1, h2⟩
          have h1' := (div_pos_iff_of_pos_right hαPos).mp h1
          have h2' := (div_lt_one hαPos).mp h2
          exact ⟨by linarith, by linarith⟩
      by_cases ht : t ∈ Ioo (2 * h) (1 - 2 * h)
      · rw [if_pos ht, if_pos (hIff.mp ht)]
      · rw [if_neg ht, if_neg (fun h' => ht (hIff.mpr h'))]
    rw [hEqAff]
    have hGM : Measurable (fun p : ℝ × ℝ => G (τ p.1) p.2) :=
      Measurable.ite (measurableSet_Ioo.preimage ((measurable_fst.sub measurable_const).div_const α))
        (hFM.comp hτMeas) measurable_const
    have hIntAffProd : Integrable (fun p : ℝ × ℝ => G (τ p.1) p.2) (volume.prod volume) := by
      refine (integrable_prod_iff hGM.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · have hAE := hGInt.prod_right_ae
        have hQ1 : QuasiMeasurePreserving (fun t : ℝ => t - 2 * h) volume volume :=
          (measurePreserving_sub_right volume (2 * h)).quasiMeasurePreserving
        have hQ2 : QuasiMeasurePreserving (fun u : ℝ => α⁻¹ * u) volume volume := by
          refine ⟨(measurable_const_mul α⁻¹).aemeasurable, ?_⟩
          rw [Real.map_volume_mul_left (inv_ne_zero hαPos.ne')]
          exact Measure.smul_absolutelyContinuous
        have hQ : QuasiMeasurePreserving τ volume volume := by
          have hComp : τ = (fun u : ℝ => α⁻¹ * u) ∘ (fun t : ℝ => t - 2 * h) := funext fun t => by
            dsimp only [τ, Function.comp_apply]; ring
          rw [hComp]; exact hQ2.comp hQ1
        exact hQ.ae hAE
      · have hNormInt : Integrable (fun s : ℝ => ∫ x : ℝ, ‖G s x‖) volume := hGInt.norm.integral_prod_left
        have hComp : (fun t : ℝ => ∫ x : ℝ, ‖G (τ t) x‖) =
            fun t => (fun s : ℝ => ∫ x : ℝ, ‖G s x‖) (α⁻¹ * (t - 2 * h)) := funext fun t => by
          dsimp only [τ]; rw [div_eq_inv_mul]
        rw [hComp]
        exact (hNormInt.comp_mul_left' (inv_ne_zero hαPos.ne')).comp_sub_right (2 * h)
    refine ⟨by rwa [Measure.volume_eq_prod], ?_⟩
    rw [Measure.volume_eq_prod, integral_prod _ hIntAffProd]
    have hComp : (fun t : ℝ => ∫ x : ℝ, G (τ t) x) =
        fun t => (fun u : ℝ => ∫ x : ℝ, G (α⁻¹ * u) x) (t - 2 * h) := funext fun t => by
      dsimp only [τ]; rw [div_eq_inv_mul]
    rw [hComp, integral_sub_right_eq_self (fun u : ℝ => ∫ x : ℝ, G (α⁻¹ * u) x) (2 * h),
      Measure.integral_comp_mul_left (g := fun s : ℝ => ∫ x : ℝ, G s x) α⁻¹,
      inv_inv, abs_of_pos hαPos, smul_eq_mul, ← integral_prod (fun p : ℝ × ℝ => G p.1 p.2) hGInt,
      show (fun p : ℝ × ℝ => G p.1 p.2) = Function.uncurry G from rfl, hGEqInd,
      ← Measure.volume_eq_prod, integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  -- Global integrability of `k_ext` and `m_ext`, and local integrability of `ρ_ext`
  have hkExtInt_and_val : Integrable (Function.uncurry k_ext) volume ∧
      (∫ p : ℝ × ℝ, k_ext p.1 p.2) ≤ 2 * α⁻¹ * K := by
    have h1 := hAffChange (F := fun p : ℝ × ℝ => (u p.1 p.2) ^ 2 * ρ p.1 p.2)
      ((huMeas.pow_const 2).mul hρMeas) hu2Int
    have hEq : Function.uncurry k_ext = fun p : ℝ × ℝ =>
        α⁻¹ ^ 2 * (if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then (u (τ p.1) p.2) ^ 2 * ρ (τ p.1) p.2 else 0) := by
      funext ⟨t, x⟩; change (if t ∈ Ioo (2 * h) (1 - 2 * h) then _ else 0) = _
      by_cases ht : t ∈ Ioo (2 * h) (1 - 2 * h)
      · rw [if_pos ht, if_pos ht]
      · rw [if_neg ht, if_neg ht, mul_zero]
    refine ⟨by rw [hEq]; exact h1.1.const_mul _, ?_⟩
    have hVal : (∫ p : ℝ × ℝ, k_ext p.1 p.2) =
        α⁻¹ * ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (u p.1 p.2) ^ 2 * ρ p.1 p.2 := by
      change (∫ p : ℝ × ℝ, Function.uncurry k_ext p) = _
      rw [hEq, integral_const_mul, h1.2]
      field_simp [hαPos.ne']
    rw [hVal]
    have h2K : (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (u p.1 p.2) ^ 2 * ρ p.1 p.2) ≤ 2 * K := by linarith only [huKinLe]
    calc α⁻¹ * ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (u p.1 p.2) ^ 2 * ρ p.1 p.2
        ≤ α⁻¹ * (2 * K) := mul_le_mul_of_nonneg_left h2K (by positivity)
      _ = 2 * α⁻¹ * K := by ring
  have hρExtLoc : LocallyIntegrable (Function.uncurry ρ_ext) volume := by
    rw [locallyIntegrable_iff]
    intro K_set hK_comp
    obtain ⟨B, hB⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let R_t : ℝ := max B 0 + 1
    have hRtPos : 0 < R_t := by dsimp only [R_t]; linarith [le_max_right B 0]
    have hSub : K_set ⊆ Icc (-R_t) R_t ×ˢ (univ : Set ℝ) := fun ⟨t, x⟩ htx => by
      have hMem := hB htx
      simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hMem
      have ht : |t| ≤ B := (le_max_left _ _).trans hMem
      have hAbs : |t| ≤ R_t := ht.trans ((le_max_left B 0).trans (by dsimp only [R_t]; linarith))
      exact ⟨abs_le.mp hAbs, mem_univ _⟩
    refine IntegrableOn.mono_set ?_ hSub
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    refine (integrable_prod_iff hρExtMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => ?_, ?_⟩
    · dsimp only [Function.uncurry, ρ_ext]; split_ifs with h1 h2
      · exact hρ₀Int
      · exact (hρWD (τ t) (hτMem t ⟨lt_of_not_ge h1, h2⟩)).1
      · exact hρ₁Int
    · have hEq (t : ℝ) : (∫ x : ℝ, ‖ρ_ext t x‖) = M := by
        have h1 : (fun x : ℝ => ‖ρ_ext t x‖) = ρ_ext t := funext fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hρExtNN t x)]
        rw [h1, hρExtMass t]
      simp_rw [Function.uncurry, hEq]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hmExtInt : Integrable (Function.uncurry m_ext) volume := by
    -- Pointwise `|m_ext| ≤ (1 / 2) * (k_ext + 1_{(2h, 1-2h)} * ρ_ext)`!
    have hρIntMid : Integrable (fun p : ℝ × ℝ => if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then ρ_ext p.1 p.2 else 0) volume := by
      have h1 : IntegrableOn (Function.uncurry ρ_ext) (Icc (2 * h) (1 - 2 * h) ×ˢ (univ : Set ℝ)) volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        refine (integrable_prod_iff hρExtMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => ?_, ?_⟩
        · dsimp only [Function.uncurry, ρ_ext]; split_ifs with h1 h2
          · exact hρ₀Int
          · exact (hρWD (τ t) (hτMem t ⟨lt_of_not_ge h1, h2⟩)).1
          · exact hρ₁Int
        · have hEq (t : ℝ) : (∫ x : ℝ, ‖ρ_ext t x‖) = M := by
            have h1 : (fun x : ℝ => ‖ρ_ext t x‖) = ρ_ext t := funext fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hρExtNN t x)]
            rw [h1, hρExtMass t]
          simp_rw [Function.uncurry, hEq]; exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hEq : (fun p : ℝ × ℝ => if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then ρ_ext p.1 p.2 else 0) =
          (Ioo (2 * h) (1 - 2 * h) ×ˢ (univ : Set ℝ)).indicator (Function.uncurry ρ_ext) := by
        funext ⟨t, x⟩; by_cases ht : t ∈ Ioo (2 * h) (1 - 2 * h)
        · rw [if_pos ht, indicator_of_mem (show (t, x) ∈ Ioo (2 * h) (1 - 2 * h) ×ˢ (univ : Set ℝ) from ⟨ht, mem_univ _⟩)]; rfl
        · have hOut : (t, x) ∉ Ioo (2 * h) (1 - 2 * h) ×ˢ (univ : Set ℝ) := fun hp => ht hp.1
          rw [if_neg ht, indicator_of_notMem hOut]
      rw [hEq]
      exact (h1.mono_set (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)).integrable_indicator
        (measurableSet_Ioo.prod MeasurableSet.univ)
    refine ((hkExtInt_and_val.1.add hρIntMid).const_mul (1 / 2 : ℝ)).mono' hmExtMeas.aestronglyMeasurable
      (ae_of_all _ fun ⟨t, x⟩ => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply, Function.uncurry]
    by_cases ht : t ∈ Ioo (2 * h) (1 - 2 * h)
    · have h1 := hQuadExt 1 t x
      have h2 := hQuadExt (-1) t x
      have hAbs : |m_ext t x| ≤ (1 / 2 : ℝ) * (k_ext t x + ρ_ext t x) := abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [if_pos ht]
    · have hZ : m_ext t x = 0 := if_neg ht
      have hK0' : k_ext t x = 0 := if_neg ht
      rw [hZ, abs_zero, hK0', if_neg ht, add_zero, mul_zero]
  -- Global weak continuity equation on `ℝ × ℝ` for any compactly supported `C^∞` `φ : ℝ × ℝ → ℝ`!
  have hGlobalWeak (φ : ℝ × ℝ → ℝ) (hφCD : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ) :
      (∫ p : ℝ × ℝ, fderiv ℝ φ p (1, 0) * ρ_ext p.1 p.2) +
      (∫ p : ℝ × ℝ, fderiv ℝ φ p (0, 1) * m_ext p.1 p.2) = 0 := by
    obtain ⟨R_φ, hRφ⟩ := hφComp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let R_c : ℝ := max R_φ 2 + 2
    have hRcPos : 0 < R_c := by dsimp only [R_c]; linarith [le_max_right R_φ 2]
    have hφSupp (t x : ℝ) (hOut : R_c - 1 < |t| ∨ R_c - 1 < |x|) : φ (t, x) = 0 := by
      by_contra hne
      have hMem := hRφ (subset_tsupport φ hne)
      simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hMem
      have h1 : |t| ≤ R_φ := (le_max_left _ _).trans hMem
      have h2 : |x| ≤ R_φ := (le_max_right _ _).trans hMem
      have h3 : R_φ < R_c - 1 := by dsimp only [R_c]; linarith [le_max_left R_φ 2]
      rcases hOut with ht | hx <;> linarith
    have hDtEq (t x : ℝ) : fderiv ℝ φ (t, x) (1, 0) = deriv (fun s => φ (s, x)) t :=
      ((hφCD.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv.symm
    have hDxEq (t x : ℝ) : fderiv ℝ φ (t, x) (0, 1) = deriv (fun y => φ (t, y)) x :=
      ((hφCD.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv.symm
    have hDtC : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0)) :=
      ((hφCD.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
    have hDxC : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1)) :=
      ((hφCD.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
    have hDtSupp (t x : ℝ) (hOut : R_c < |t| ∨ R_c < |x|) : fderiv ℝ φ (t, x) (1, 0) = 0 := by
      rw [hDtEq]; rcases hOut with ht | hx
      · exact deriv_eq_zero_of_supp (fun s hs => hφSupp s x (Or.inl (by linarith))) ht
      · have h0 : (fun s => φ (s, x)) = fun _ => (0 : ℝ) := funext fun s => hφSupp s x (Or.inr (by linarith))
        rw [h0, deriv_const]
    have hDxSupp (t x : ℝ) (hOut : R_c < |t| ∨ R_c < |x|) : fderiv ℝ φ (t, x) (0, 1) = 0 := by
      rw [hDxEq]; rcases hOut with ht | hx
      · have h0 : (fun y => φ (t, y)) = fun _ => (0 : ℝ) := funext fun y => hφSupp t y (Or.inl (by linarith))
        rw [h0, deriv_const]
      · exact deriv_eq_zero_of_supp (fun y hy => hφSupp t y (Or.inr (by linarith))) hx
    have hIntT : Integrable (fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0) * ρ_ext p.1 p.2) (volume.prod volume) := by
      have hK : IsCompact (Icc (-R_c) R_c ×ˢ Icc (-R_c) R_c) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hDtC.continuousOn
      have hDom : Integrable ((Icc (-R_c) R_c ×ˢ Icc (-R_c) R_c).indicator (fun p => max B 0 * ρ_ext p.1 p.2)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact IntegrableOn.integrable_indicator ((hρExtLoc.integrableOn_isCompact hK).const_mul (max B 0))
          (measurableSet_Icc.prod measurableSet_Icc)
      refine hDom.mono' (hDtC.aestronglyMeasurable.mul hρExtMeas.aestronglyMeasurable) (ae_of_all _ fun ⟨t, x⟩ => ?_)
      by_cases hIn : (t, x) ∈ Icc (-R_c) R_c ×ˢ Icc (-R_c) R_c
      · rw [indicator_of_mem hIn, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρExtNN t x)]
        have h1 := (hB (t, x) hIn).trans (le_max_left _ 0); rw [Real.norm_eq_abs] at h1
        exact mul_le_mul_of_nonneg_right h1 (hρExtNN t x)
      · rw [indicator_of_notMem hIn]
        have hOut : R_c < |t| ∨ R_c < |x| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hIn
          rcases hIn with (h1 | h1) | (h2 | h2)
          · exact Or.inl (lt_abs.mpr (Or.inr (by linarith)))
          · exact Or.inl (lt_abs.mpr (Or.inl h1))
          · exact Or.inr (lt_abs.mpr (Or.inr (by linarith)))
          · exact Or.inr (lt_abs.mpr (Or.inl h2))
        rw [hDtSupp t x hOut, zero_mul, norm_zero]
    -- Split `∫ fderiv φ (1, 0) * ρ_ext` into `t ∈ [-R_c, 2h]`, `[2h, 1 - 2h]`, `[1 - 2h, R_c]`!
    have h2hIn : -R_c < 2 * h ∧ 1 - 2 * h < R_c := by
      have h2 : (2 : ℝ) < R_c := by dsimp only [R_c]; linarith [le_max_right R_φ 2]
      exact ⟨by linarith, by linarith⟩
    have hT1 : (∫ p : ℝ × ℝ, fderiv ℝ φ p (1, 0) * ρ_ext p.1 p.2) =
        (∫ x : ℝ, φ (2 * h, x) * ρ₀ x) - (∫ x : ℝ, φ (1 - 2 * h, x) * ρ₁ x) +
        (∫ t in (2 * h)..(1 - 2 * h), ∫ x : ℝ, deriv (fun s => φ (s, x)) t * ρ (τ t) x) := by
      rw [Measure.volume_eq_prod, integral_prod _ hIntT]
      have hSuppOut (t : ℝ) (ht : t ∉ Icc (-R_c) R_c) : (∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x) = 0 := by
        have hOut : R_c < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht; rw [lt_abs]
          rcases ht with h1 | h2; exact Or.inr (by linarith); exact Or.inl h2
        refine integral_eq_zero_of_ae (ae_of_all _ fun x => by dsimp only; rw [hDtSupp t x (Or.inl hOut), zero_mul]; rfl)
      have hBox : (∫ t : ℝ, ∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x) =
          ∫ t in (-R_c)..R_c, ∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x := by
        rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
          ← integral_indicator measurableSet_Icc]
        congr 1; funext t; by_cases ht : t ∈ Icc (-R_c) R_c
        · rw [indicator_of_mem ht]
        · rw [indicator_of_notMem ht, hSuppOut t ht]
      rw [hBox]
      have hIntOut : Integrable (fun t : ℝ => ∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x) volume :=
        hIntT.integral_prod_left
      have hSp1 := intervalIntegral.integral_add_adjacent_intervals
        (hIntOut.intervalIntegrable (a := -R_c) (b := 2 * h))
        (hIntOut.intervalIntegrable (a := 2 * h) (b := R_c))
      have hSp2 := intervalIntegral.integral_add_adjacent_intervals
        (hIntOut.intervalIntegrable (a := 2 * h) (b := 1 - 2 * h))
        (hIntOut.intervalIntegrable (a := 1 - 2 * h) (b := R_c))
      -- Left piece `[-R_c, 2h]`: Fubini + FTC gives `+ ∫ φ(2h, x) ρ₀(x)`
      have hLeft : (∫ t in (-R_c)..(2 * h), ∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x) =
          ∫ x : ℝ, φ (2 * h, x) * ρ₀ x := by
        have hEqL : (∫ t in (-R_c)..(2 * h), ∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x) =
            ∫ t in Ioc (-R_c) (2 * h), ∫ x : ℝ, deriv (fun s => φ (s, x)) t * ρ₀ x := by
          rw [intervalIntegral.integral_of_le h2hIn.1.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          congr 1; funext x; rw [hDtEq, show ρ_ext t x = ρ₀ x from if_pos ht.2]
        rw [hEqL]
        have hIntL : Integrable (fun p : ℝ × ℝ => deriv (fun s => φ (s, p.2)) p.1 * ρ₀ p.2)
            ((volume.restrict (Ioc (-R_c) (2 * h))).prod volume) := by
          rw [show (volume.restrict (Ioc (-R_c) (2 * h))).prod (volume : Measure ℝ) =
            (volume.prod volume).restrict (Ioc (-R_c) (2 * h) ×ˢ (univ : Set ℝ)) by
              rw [← Measure.prod_restrict, Measure.restrict_univ]]
          refine (hIntT.mono_measure Measure.restrict_le_self).congr ?_
          exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun ⟨t, x⟩ ht => by
            dsimp only; rw [hDtEq, show ρ_ext t x = ρ₀ x from if_pos ht.1.2]
        rw [integral_integral_swap (f := fun t x => deriv (fun s => φ (s, x)) t * ρ₀ x) hIntL]
        congr 1; funext x
        rw [integral_mul_const, ← intervalIntegral.integral_of_le h2hIn.1.le]
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R_c) (b := 2 * h)
          (f := fun s => φ (s, x)) (f' := fun s => deriv (fun r => φ (r, x)) s)
          (fun s _ => by
            have hD : DifferentiableAt ℝ (fun r => φ (r, x)) s :=
              ((hφCD.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s
                ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))).differentiableAt
            exact hD.hasDerivAt)
          ((hDtC.comp (continuous_id.prodMk continuous_const)).congr (fun s => hDtEq s x) |>.intervalIntegrable (-R_c) (2 * h))
        rw [hFTC, hφSupp (-R_c) x (Or.inl (by rw [abs_neg, abs_of_pos hRcPos]; linarith)), sub_zero]
      -- Right piece `[1 - 2h, R_c]`: Fubini + FTC gives `- ∫ φ(1 - 2h, x) ρ₁(x)`
      have hRight : (∫ t in (1 - 2 * h)..R_c, ∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x) =
          -(∫ x : ℝ, φ (1 - 2 * h, x) * ρ₁ x) := by
        have hEqR : (∫ t in (1 - 2 * h)..R_c, ∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x) =
            ∫ t in Ioc (1 - 2 * h) R_c, ∫ x : ℝ, deriv (fun s => φ (s, x)) t * ρ₁ x := by
          rw [intervalIntegral.integral_of_le h2hIn.2.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          congr 1; funext x
          have h1 : ¬ t ≤ 2 * h := by linarith [ht.1]
          have h2 : ¬ t < 1 - 2 * h := not_lt_of_ge ht.1.le
          rw [hDtEq]; dsimp only [ρ_ext]; rw [if_neg h1, if_neg h2]
        rw [hEqR]
        have hIntR : Integrable (fun p : ℝ × ℝ => deriv (fun s => φ (s, p.2)) p.1 * ρ₁ p.2)
            ((volume.restrict (Ioc (1 - 2 * h) R_c)).prod volume) := by
          rw [show (volume.restrict (Ioc (1 - 2 * h) R_c)).prod (volume : Measure ℝ) =
            (volume.prod volume).restrict (Ioc (1 - 2 * h) R_c ×ˢ (univ : Set ℝ)) by
              rw [← Measure.prod_restrict, Measure.restrict_univ]]
          refine (hIntT.mono_measure Measure.restrict_le_self).congr ?_
          exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun ⟨t, x⟩ ht => by
            have h1 : ¬ t ≤ 2 * h := by linarith [ht.1.1]
            have h2 : ¬ t < 1 - 2 * h := not_lt_of_ge ht.1.1.le
            dsimp only; rw [hDtEq]; dsimp only [ρ_ext]; rw [if_neg h1, if_neg h2]
        rw [integral_integral_swap (f := fun t x => deriv (fun s => φ (s, x)) t * ρ₁ x) hIntR, ← integral_neg]
        congr 1; funext x
        rw [integral_mul_const, ← intervalIntegral.integral_of_le h2hIn.2.le]
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1 - 2 * h) (b := R_c)
          (f := fun s => φ (s, x)) (f' := fun s => deriv (fun r => φ (r, x)) s)
          (fun s _ => by
            have hD : DifferentiableAt ℝ (fun r => φ (r, x)) s :=
              ((hφCD.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s
                ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))).differentiableAt
            exact hD.hasDerivAt)
          ((hDtC.comp (continuous_id.prodMk continuous_const)).congr (fun s => hDtEq s x) |>.intervalIntegrable (1 - 2 * h) R_c)
        rw [hFTC, hφSupp R_c x (Or.inl (by rw [abs_of_pos hRcPos]; linarith)), zero_sub]; ring
      -- Middle piece `[2h, 1 - 2h]`
      have hMid : (∫ t in (2 * h)..(1 - 2 * h), ∫ x : ℝ, fderiv ℝ φ (t, x) (1, 0) * ρ_ext t x) =
          ∫ t in (2 * h)..(1 - 2 * h), ∫ x : ℝ, deriv (fun s => φ (s, x)) t * ρ (τ t) x := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        congr 1; funext x
        rw [hDtEq]; dsimp only [ρ_ext]; rw [if_neg (not_le.mpr ht.1), if_pos ht.2]
      linarith only [hSp1, hSp2, hLeft, hRight, hMid]
    -- Apply `hWeakCont` to `ψ(s, x) := φ(2 * h + α * s, x)`!
    let ψ (s x : ℝ) : ℝ := φ (2 * h + α * s, x)
    have hψCD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ψ) :=
      hφCD.comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    have hψTest : SmoothCompactTest ψ :=
      smoothCompactTest_of_contDiffTop hRcPos hψCD fun s x hx => hφSupp _ x (Or.inr (by linarith))
    have hψ0 (x : ℝ) : ψ 0 x = φ (2 * h, x) := by dsimp only [ψ]; ring_nf
    have hψ1 (x : ℝ) : ψ 1 x = φ (1 - 2 * h, x) := by
      dsimp only [ψ, α]; congr 1; ext <;> ring
    have hψDt (s x : ℝ) : deriv (fun r => ψ r x) s = α * deriv (fun t => φ (t, x)) (2 * h + α * s) := by
      have h1 : HasDerivAt (fun r => 2 * h + α * r) α s := by
        simpa using ((hasDerivAt_id s).const_mul α).const_add (2 * h)
      have h2 := ((hφCD.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) (2 * h + α * s)).hasDerivAt.comp s h1
      have h2' := h2.deriv
      simpa only [Function.comp_def, id_eq, ψ, mul_comm] using h2'
    have hψDx (s x : ℝ) : deriv (ψ s) x = deriv (fun y => φ (2 * h + α * s, y)) x := rfl
    have hMidEq : (∫ t in (2 * h)..(1 - 2 * h), ∫ x : ℝ, deriv (fun s => φ (s, x)) t * ρ (τ t) x) =
        ∫ s in (0 : ℝ)..1, ∫ x : ℝ, deriv (fun r => ψ r x) s * ρ s x := by
      have hCh := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (f := fun t : ℝ => ∫ x : ℝ, deriv (fun s => φ (s, x)) t * ρ (τ t) x) hαPos.ne' (2 * h)
      have hA0 : α * 0 + 2 * h = 2 * h := by ring
      have hA1 : α * 1 + 2 * h = 1 - 2 * h := by dsimp only [α]; ring
      rw [hA0, hA1] at hCh
      have hEqSmul : α • (α⁻¹ • ∫ t in (2 * h)..(1 - 2 * h), ∫ x : ℝ, deriv (fun s => φ (s, x)) t * ρ (τ t) x) =
          ∫ t in (2 * h)..(1 - 2 * h), ∫ x : ℝ, deriv (fun s => φ (s, x)) t * ρ (τ t) x := by
        rw [smul_smul, mul_inv_cancel₀ hαPos.ne', one_smul]
      rw [← hEqSmul, ← hCh, smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← integral_const_mul]; congr 1; funext x
      have hτEq : τ (α * s + 2 * h) = s := by dsimp only [τ]; field_simp [hαPos.ne']; ring
      rw [hτEq, hψDt, show 2 * h + α * s = α * s + 2 * h by ring]; ring
    have hM2Eq : (∫ p : ℝ × ℝ, fderiv ℝ φ p (0, 1) * m_ext p.1 p.2) =
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), deriv (ψ p.1) p.2 * (u p.1 p.2 * ρ p.1 p.2) := by
      have hIntUρ : Integrable (fun p : ℝ × ℝ => deriv (ψ p.1) p.2 * (u p.1 p.2 * ρ p.1 p.2))
          (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
        obtain ⟨Bψ, hBψ0, hBψ⟩ := hψTest.uniform_bounds
        have hIntρ01 : Integrable (fun p : ℝ × ℝ => ρ p.1 p.2) (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
          refine ⟨hρMeas.aestronglyMeasurable.restrict, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (f := fun p : ℝ × ℝ => ρ p.1 p.2) (ae_of_all _ fun p => hρNN p.1 p.2)]
          have hTot := regularLimitSpaceTimeMeasure_total hL hReg
          unfold regularLimitSpaceTimeMeasure at hTot
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hTot
          rw [hTot]; exact ENNReal.ofReal_lt_top
        refine ((hu2Int.add hIntρ01).const_mul (Bψ / 2)).mono'
          ((hψTest.hCont1.aestronglyMeasurable.mul (huMeas.aestronglyMeasurable.mul hρMeas.aestronglyMeasurable)).restrict) ?_
        refine (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun ⟨s, x⟩ hs => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρNN s x)]
        have h1 : |deriv (ψ s) x| ≤ Bψ := (hBψ s (Ioo_subset_Icc_self hs.1) x).2.1
        have hAM : |u s x| * ρ s x ≤ (1 / 2 : ℝ) * ((u s x) ^ 2 * ρ s x + ρ s x) := by
          have := mul_nonneg (sq_nonneg (|u s x| - 1)) (hρNN s x)
          rw [sub_sq, sq_abs] at this; linarith
        have h2 := mul_le_mul h1 hAM (mul_nonneg (abs_nonneg _) (hρNN s x)) hBψ0
        change _ ≤ Bψ / 2 * ((u s x) ^ 2 * ρ s x + ρ s x)
        linarith only [h2]
      have hA := hAffChange (F := fun p : ℝ × ℝ => deriv (ψ p.1) p.2 * (u p.1 p.2 * ρ p.1 p.2))
        (hψTest.hCont1.measurable.mul (huMeas.mul hρMeas)) hIntUρ
      have hEqM : (fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1) * m_ext p.1 p.2) =
          fun p => α⁻¹ * (if p.1 ∈ Ioo (2 * h) (1 - 2 * h) then
            deriv (ψ (τ p.1)) p.2 * (u (τ p.1) p.2 * ρ (τ p.1) p.2) else 0) := by
        funext ⟨t, x⟩; change (fderiv ℝ φ (t, x) (0, 1) * if t ∈ Ioo (2 * h) (1 - 2 * h) then _ else 0) = _
        by_cases ht : t ∈ Ioo (2 * h) (1 - 2 * h)
        · rw [if_pos ht, if_pos ht, hDxEq, hψDx]
          have hArg : 2 * h + α * τ t = t := by dsimp only [τ]; field_simp [hαPos.ne']; ring
          rw [hArg]; ring
        · rw [if_neg ht, if_neg ht, mul_zero, mul_zero]
      rw [hEqM, integral_const_mul, hA.2, ← mul_assoc, inv_mul_cancel₀ hαPos.ne', one_mul]
    have hW := hWeakCont ψ hψTest
    simp_rw [hψ0, hψ1] at hW
    rw [hT1, hMidEq, hM2Eq]
    linarith only [hW]
  -- Step 2: Separable 2D mollification `(ρ_moll, m_moll)` via `HasCompactSupport.contDiff_convolution_right`!
  let r : ℝ := h / 2
  have hrPos : 0 < r := half_pos hh0
  let ηt := symmMoll1D r hrPos
  let ηx := symmMoll1D a ha0
  obtain ⟨hηtCD, hηtNN, hηtInt1, hηtSupp, _, _, _⟩ := symmMoll1D_props hrPos
  obtain ⟨hηxCD, hηxNN, hηxInt1, hηxSupp, _, _, _⟩ := symmMoll1D_props ha0
  let Φ (p : ℝ × ℝ) : ℝ := ηt p.1 * ηx p.2
  have hΦCD : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    (hηtCD.comp contDiff_fst).mul (hηxCD.comp contDiff_snd)
  have hΦNN (p : ℝ × ℝ) : 0 ≤ Φ p := mul_nonneg (hηtNN p.1) (hηxNN p.2)
  have hΦSupp (p : ℝ × ℝ) (hOut : r ≤ |p.1| ∨ a ≤ |p.2|) : Φ p = 0 := by
    dsimp only [Φ, ηt, ηx]; rcases hOut with h1 | h2
    · rw [hηtSupp p.1 h1, zero_mul]
    · rw [hηxSupp p.2 h2, mul_zero]
  have hΦComp : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -r) (b := r)).prod (isCompact_Icc (a := -a) (b := a))) ?_
    intro ⟨s, y⟩ hne; contrapose! hne; simp only [Function.mem_support, ne_eq, not_not]
    refine hΦSupp (s, y) ?_
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hne
    rcases hne with (h1 | h1) | (h2 | h2)
    · exact Or.inl (le_abs.mpr (Or.inr (by linarith)))
    · exact Or.inl (le_abs.mpr (Or.inl h1.le))
    · exact Or.inr (le_abs.mpr (Or.inr (by linarith)))
    · exact Or.inr (le_abs.mpr (Or.inl h2.le))
  have hΦInt1 : (∫ p : ℝ × ℝ, Φ p) = 1 := by
    have hηtInt : Integrable ηt volume := integrable_of_continuous_supp hrPos.le hηtCD.continuous fun s hs => hηtSupp s hs.le
    have hηxInt : Integrable ηx volume := integrable_of_continuous_supp ha0.le hηxCD.continuous fun s hs => hηxSupp s hs.le
    rw [Measure.volume_eq_prod, integral_prod _ (hηtInt.mul_prod hηxInt)]
    dsimp only [Φ, ηt, ηx]
    simp_rw [integral_const_mul, hηxInt1, mul_one, hηtInt1]
  let mulCLM : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let ρ_moll_u : ℝ × ℝ → ℝ := (Function.uncurry ρ_ext) ⋆[mulCLM, volume] Φ
  let m_moll_u : ℝ × ℝ → ℝ := (Function.uncurry m_ext) ⋆[mulCLM, volume] Φ
  let ρ_moll (t x : ℝ) : ℝ := ρ_moll_u (t, x)
  let m_moll (t x : ℝ) : ℝ := m_moll_u (t, x)
  have hρMollCD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ρ_moll) :=
    hΦComp.contDiff_convolution_right mulCLM hρExtLoc hΦCD
  have hmMollCD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry m_moll) :=
    hΦComp.contDiff_convolution_right mulCLM hmExtInt.locallyIntegrable hΦCD
  have hρMollEq (t x : ℝ) : ρ_moll t x = ∫ q : ℝ × ℝ, ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2) := by
    change ((Function.uncurry ρ_ext) ⋆[mulCLM, volume] Φ) (t, x) = _
    rw [convolution_def]; rfl
  have hmMollEq (t x : ℝ) : m_moll t x = ∫ q : ℝ × ℝ, m_ext q.1 q.2 * Φ (t - q.1, x - q.2) := by
    change ((Function.uncurry m_ext) ⋆[mulCLM, volume] Φ) (t, x) = _
    rw [convolution_def]; rfl
  have hρMollNN (t x : ℝ) : 0 ≤ ρ_moll t x := by
    rw [hρMollEq]; exact integral_nonneg fun q => mul_nonneg (hρExtNN q.1 q.2) (hΦNN _)
  have hρMollSupp (t x : ℝ) (hx : R_base + 1 < |x|) : ρ_moll t x = 0 := by
    rw [hρMollEq]; refine integral_eq_zero_of_ae (ae_of_all _ fun ⟨s, y⟩ => ?_)
    dsimp only
    by_cases hy : |x - y| < a
    · have hOut : R_base < |y| := by have := abs_sub_abs_le_abs_sub x y; linarith
      rw [hρExtSupp s y hOut, zero_mul]; rfl
    · rw [hΦSupp (t - s, x - y) (Or.inr (le_of_not_gt hy)), mul_zero]; rfl
  have hmMollSupp (t x : ℝ) (hx : R_base + 1 < |x|) : m_moll t x = 0 := by
    rw [hmMollEq]; refine integral_eq_zero_of_ae (ae_of_all _ fun ⟨s, y⟩ => ?_)
    dsimp only
    by_cases hy : |x - y| < a
    · have hOut : R_base < |y| := by have := abs_sub_abs_le_abs_sub x y; linarith
      rw [hmExtSupp s y hOut, zero_mul]; rfl
    · rw [hΦSupp (t - s, x - y) (Or.inr (le_of_not_gt hy)), mul_zero]; rfl
  -- Exact slice formula for `ρ_moll t x` and total mass `∫ x, ρ_moll t x = M`!
  have hρMollSliceInt (t x : ℝ) : Integrable (fun q : ℝ × ℝ => ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) (volume.prod volume) := by
    have hK : IsCompact (Icc (t - r) (t + r) ×ˢ Icc (x - a) (x + a)) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨BΦ, hBΦ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦCD.continuous.continuousOn
      (s := Icc (-r) r ×ˢ Icc (-a) a)
    have hDom : Integrable ((Icc (t - r) (t + r) ×ˢ Icc (x - a) (x + a)).indicator (fun q => max BΦ 0 * ρ_ext q.1 q.2)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact IntegrableOn.integrable_indicator ((hρExtLoc.integrableOn_isCompact hK).const_mul (max BΦ 0))
        (measurableSet_Icc.prod measurableSet_Icc)
    refine hDom.mono' (hρExtMeas.aestronglyMeasurable.mul
      (hΦCD.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)
      (ae_of_all _ fun ⟨s, y⟩ => ?_)
    by_cases hIn : (s, y) ∈ Icc (t - r) (t + r) ×ˢ Icc (x - a) (x + a)
    · rw [indicator_of_mem hIn, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρExtNN s y), abs_of_nonneg (hΦNN _)]
      have h1 := (hBΦ (t - s, x - y) ⟨⟨by linarith [hIn.1.2], by linarith [hIn.1.1]⟩,
        ⟨by linarith [hIn.2.2], by linarith [hIn.2.1]⟩⟩).trans (le_max_left _ 0)
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦNN _)] at h1
      calc ρ_ext s y * Φ (t - s, x - y) ≤ ρ_ext s y * max BΦ 0 := mul_le_mul_of_nonneg_left h1 (hρExtNN s y)
        _ = max BΦ 0 * ρ_ext s y := mul_comm _ _
    · rw [indicator_of_notMem hIn]
      have hOut : r ≤ |t - s| ∨ a ≤ |x - y| := by
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at hIn
        rcases hIn with (h1 | h1) | (h2 | h2)
        · exact Or.inl (le_abs.mpr (Or.inl (by linarith)))
        · exact Or.inl (le_abs.mpr (Or.inr (by linarith)))
        · exact Or.inr (le_abs.mpr (Or.inl (by linarith)))
        · exact Or.inr (le_abs.mpr (Or.inr (by linarith)))
      rw [hΦSupp _ hOut, mul_zero, norm_zero]
  have hρMollMass (t : ℝ) : (∫ x : ℝ, ρ_moll t x) = M := by
    have hIntTriple : Integrable (fun p : ℝ × (ℝ × ℝ) => ρ_ext p.2.1 p.2.2 * Φ (t - p.2.1, p.1 - p.2.2))
        (volume.prod (volume.prod volume)) := by
      have hMeas : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => ρ_ext p.2.1 p.2.2 * Φ (t - p.2.1, p.1 - p.2.2))
          (volume.prod (volume.prod volume)) :=
        (hρExtMeas.comp measurable_snd).aestronglyMeasurable.mul
          (hΦCD.continuous.comp ((continuous_const.sub (continuous_fst.comp continuous_snd)).prodMk
            (continuous_fst.sub (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
      refine (integrable_prod_iff' hMeas).mpr ⟨ae_of_all _ fun ⟨s, y⟩ => ?_, ?_⟩
      · have hηxInt : Integrable ηx volume := integrable_of_continuous_supp ha0.le hηxCD.continuous fun u hu => hηxSupp u hu.le
        have hEq : (fun x : ℝ => ρ_ext s y * Φ (t - s, x - y)) = fun x => (ρ_ext s y * ηt (t - s)) * ηx (x - y) :=
          funext fun x => by dsimp only [Φ]; ring
        rw [hEq]; exact (hηxInt.comp_sub_right y).const_mul _
      · have hEq (q : ℝ × ℝ) : (∫ x : ℝ, ‖ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)‖) = ρ_ext q.1 q.2 * ηt (t - q.1) := by
          have h1 : (fun x : ℝ => ‖ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)‖) = fun x => (ρ_ext q.1 q.2 * ηt (t - q.1)) * ηx (x - q.2) :=
            funext fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρExtNN q.1 q.2) (hΦNN _))]; dsimp only [Φ]; ring
          rw [h1, integral_const_mul, integral_sub_right_eq_self ηx q.2, hηxInt1, mul_one]
        simp_rw [hEq]
        refine (integrable_prod_iff (hρExtMeas.aestronglyMeasurable.mul
          (hηtCD.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable)).mpr ⟨ae_of_all _ fun s => ?_, ?_⟩
        · change Integrable (fun y : ℝ => ρ_ext s y * ηt (t - s)) volume
          by_cases h1 : s ≤ 2 * h
          · simp only [ρ_ext, if_pos h1]; exact hρ₀Int.mul_const _
          · by_cases h2 : s < 1 - 2 * h
            · simp only [ρ_ext, if_neg h1, if_pos h2]
              exact (hρWD (τ s) (hτMem s ⟨lt_of_not_ge h1, h2⟩)).1.mul_const _
            · simp only [ρ_ext, if_neg h1, if_neg h2]; exact hρ₁Int.mul_const _
        · have hSl (s : ℝ) : (∫ y : ℝ, ‖ρ_ext s y * ηt (t - s)‖) = M * ηt (t - s) := by
            have h1 : (fun y : ℝ => ‖ρ_ext s y * ηt (t - s)‖) = fun y => ρ_ext s y * ηt (t - s) :=
              funext fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρExtNN s y) (hηtNN _))]
            rw [h1, integral_mul_const, hρExtMass s]
          change Integrable (fun s : ℝ => ∫ y : ℝ, ‖ρ_ext s y * ηt (t - s)‖) volume
          simp_rw [hSl]
          have hηtInt : Integrable ηt volume := integrable_of_continuous_supp hrPos.le hηtCD.continuous fun u hu => hηtSupp u hu.le
          exact (hηtInt.comp_sub_left t).const_mul M
    simp_rw [hρMollEq, Measure.volume_eq_prod]
    rw [integral_integral_swap (f := fun (x : ℝ) (q : ℝ × ℝ) => ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) hIntTriple]
    have hInX (q : ℝ × ℝ) : (∫ x : ℝ, ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) = ρ_ext q.1 q.2 * ηt (t - q.1) := by
      have h1 : (fun x : ℝ => ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) = fun x => (ρ_ext q.1 q.2 * ηt (t - q.1)) * ηx (x - q.2) :=
        funext fun x => by dsimp only [Φ]; ring
      rw [h1, integral_const_mul, integral_sub_right_eq_self ηx q.2, hηxInt1, mul_one]
    simp_rw [hInX]
    have hIntQ : Integrable (fun q : ℝ × ℝ => ρ_ext q.1 q.2 * ηt (t - q.1)) (volume.prod volume) := by
      have h1 := hIntTriple.integral_prod_right
      exact h1.congr (ae_of_all _ fun q => hInX q)
    rw [integral_prod _ hIntQ]
    simp_rw [integral_mul_const, hρExtMass, integral_const_mul, integral_sub_left_eq_self ηt volume t]
    dsimp only [ηt]; rw [hηtInt1, mul_one]
  -- Exact endpoint formulas for `ρ_moll 0` and `ρ_moll 1`!
  have hρMoll0 (x : ℝ) : ρ_moll 0 x = ∫ y : ℝ, ηx (x - y) * ρ₀ y := by
    rw [hρMollEq, Measure.volume_eq_prod, integral_prod _ (hρMollSliceInt 0 x)]
    have hSlice (s : ℝ) : (∫ y : ℝ, ρ_ext s y * Φ (0 - s, x - y)) = ηt (0 - s) * ∫ y : ℝ, ηx (x - y) * ρ₀ y := by
      by_cases hs : |0 - s| < r
      · have hsLe : s ≤ 2 * h := by rw [abs_lt] at hs; dsimp only [r] at hs; linarith
        rw [← integral_const_mul]; congr 1; funext y
        rw [show ρ_ext s y = ρ₀ y from if_pos hsLe]; dsimp only [Φ]; ring
      · dsimp only [ηt]; rw [hηtSupp (0 - s) (le_of_not_gt hs), zero_mul]
        refine integral_eq_zero_of_ae (ae_of_all _ fun y => by
          dsimp only [Φ, ηt]; rw [hηtSupp (0 - s) (le_of_not_gt hs), zero_mul, mul_zero]; rfl)
    simp_rw [hSlice, integral_mul_const, integral_sub_left_eq_self ηt volume 0]
    dsimp only [ηt]; rw [hηtInt1, one_mul]
  have hρMoll1 (x : ℝ) : ρ_moll 1 x = ∫ y : ℝ, ηx (x - y) * ρ₁ y := by
    rw [hρMollEq, Measure.volume_eq_prod, integral_prod _ (hρMollSliceInt 1 x)]
    have hSlice (s : ℝ) : (∫ y : ℝ, ρ_ext s y * Φ (1 - s, x - y)) = ηt (1 - s) * ∫ y : ℝ, ηx (x - y) * ρ₁ y := by
      by_cases hs : |1 - s| < r
      · have hsGe : 1 - 2 * h ≤ s := by rw [abs_lt] at hs; dsimp only [r] at hs; linarith
        rw [← integral_const_mul]; congr 1; funext y
        have h1 : ¬ s ≤ 2 * h := by linarith
        have h2 : ¬ s < 1 - 2 * h := not_lt_of_ge hsGe
        have hEq : ρ_ext s y = ρ₁ y := by dsimp only [ρ_ext]; rw [if_neg h1, if_neg h2]
        rw [hEq]; dsimp only [Φ]; ring
      · dsimp only [ηt]; rw [hηtSupp (1 - s) (le_of_not_gt hs), zero_mul]
        refine integral_eq_zero_of_ae (ae_of_all _ fun y => by
          dsimp only [Φ, ηt]; rw [hηtSupp (1 - s) (le_of_not_gt hs), zero_mul, mul_zero]; rfl)
    simp_rw [hSlice, integral_mul_const, integral_sub_left_eq_self ηt volume 1]
    dsimp only [ηt]; rw [hηtInt1, one_mul]
  -- Exact pointwise continuity equation `∂_t ρ_moll + ∂_x m_moll = 0` everywhere!
  have hMollContEq (t x : ℝ) : deriv (fun s => ρ_moll s x) t + deriv (m_moll t) x = 0 := by
    have hFρ := hΦComp.hasFDerivAt_convolution_right (L := mulCLM) hρExtLoc (hΦCD.of_le (WithTop.coe_le_coe.mpr le_top)) (t, x)
    have hFm := hΦComp.hasFDerivAt_convolution_right (L := mulCLM) hmExtInt.locallyIntegrable (hΦCD.of_le (WithTop.coe_le_coe.mpr le_top)) (t, x)
    have hDt : deriv (fun s => ρ_moll s x) t = ∫ q : ℝ × ℝ, ρ_ext q.1 q.2 * fderiv ℝ Φ (t - q.1, x - q.2) (1, 0) := by
      have h1 := (hFρ.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
      have hEqF : (fun s => ρ_moll s x) = (Function.uncurry ρ_ext ⋆[mulCLM, volume] Φ) ∘ fun s => (id s, x) := rfl
      rw [hEqF, h1, convolution_precompR_apply mulCLM hρExtLoc (hΦComp.fderiv ℝ)
        (hΦCD.continuous_fderiv (by simp)), convolution_def]
      rfl
    have hDx : deriv (m_moll t) x = ∫ q : ℝ × ℝ, m_ext q.1 q.2 * fderiv ℝ Φ (t - q.1, x - q.2) (0, 1) := by
      have h1 := (hFm.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv
      have hEqF : m_moll t = (Function.uncurry m_ext ⋆[mulCLM, volume] Φ) ∘ Prod.mk t := rfl
      rw [hEqF, h1, convolution_precompR_apply mulCLM hmExtInt.locallyIntegrable (hΦComp.fderiv ℝ)
        (hΦCD.continuous_fderiv (by simp)), convolution_def]
      rfl
    -- Apply `hGlobalWeak` to `φ(q) := Φ((t, x) - q)`!
    let φ (q : ℝ × ℝ) : ℝ := Φ (t - q.1, x - q.2)
    have hφCD : ContDiff ℝ (⊤ : ℕ∞) φ :=
      hΦCD.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd))
    have hφComp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := t - r) (b := t + r)).prod (isCompact_Icc (a := x - a) (b := x + a))) ?_
      intro ⟨s, y⟩ hne; contrapose! hne; simp only [Function.mem_support, ne_eq, not_not]
      dsimp only [φ]; refine hΦSupp (t - s, x - y) ?_
      simp only [mem_prod, mem_Icc, not_and_or, not_le] at hne
      rcases hne with (h1 | h1) | (h2 | h2)
      · exact Or.inl (le_abs.mpr (Or.inl (by linarith)))
      · exact Or.inl (le_abs.mpr (Or.inr (by linarith)))
      · exact Or.inr (le_abs.mpr (Or.inl (by linarith)))
      · exact Or.inr (le_abs.mpr (Or.inr (by linarith)))
    have hφFDeriv (q : ℝ × ℝ) (v : ℝ × ℝ) : fderiv ℝ φ q v = -(fderiv ℝ Φ (t - q.1, x - q.2) v) := by
      have hSub : HasFDerivAt (fun p : ℝ × ℝ => (t, x) - p) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
        simpa only [zero_sub, id_eq] using (hasFDerivAt_const (𝕜 := ℝ) (t, x) q).fun_sub (hasFDerivAt_id (𝕜 := ℝ) q)
      have hC := (hΦCD.differentiable (by simp) ((t, x) - q)).hasFDerivAt.comp q hSub
      have hEq : φ = Φ ∘ fun p => (t, x) - p := rfl
      rw [hEq, hC.fderiv]; simp; rfl
    have hW := hGlobalWeak φ hφCD hφComp
    simp_rw [hφFDeriv, neg_mul, integral_neg] at hW
    rw [hDt, hDx]
    have hEq1 : (∫ q : ℝ × ℝ, ρ_ext q.1 q.2 * fderiv ℝ Φ (t - q.1, x - q.2) (1, 0)) =
        ∫ q : ℝ × ℝ, fderiv ℝ Φ (t - q.1, x - q.2) (1, 0) * ρ_ext q.1 q.2 := by
      congr 1; funext q; ring
    have hEq2 : (∫ q : ℝ × ℝ, m_ext q.1 q.2 * fderiv ℝ Φ (t - q.1, x - q.2) (0, 1)) =
        ∫ q : ℝ × ℝ, fderiv ℝ Φ (t - q.1, x - q.2) (0, 1) * m_ext q.1 q.2 := by
      congr 1; funext q; ring
    rw [hEq1, hEq2]; linarith only [hW]
  -- Pointwise kinetic contraction `m_moll(t, x)² ≤ ρ_moll(t, x) * K_moll(t, x)` via quadratic discriminant!
  let K_moll (t x : ℝ) : ℝ := ∫ q : ℝ × ℝ, k_ext q.1 q.2 * Φ (t - q.1, x - q.2)
  have hKMollNN (t x : ℝ) : 0 ≤ K_moll t x := integral_nonneg fun q => mul_nonneg (hkExtNN q.1 q.2) (hΦNN _)
  have hQuadMoll (c t x : ℝ) : 0 ≤ c ^ 2 * ρ_moll t x - 2 * c * m_moll t x + K_moll t x := by
    have hIntK : Integrable (fun q : ℝ × ℝ => k_ext q.1 q.2 * Φ (t - q.1, x - q.2)) volume := by
      obtain ⟨BΦ, hBΦ⟩ := hΦComp.exists_bound_of_continuous hΦCD.continuous
      refine (hkExtInt_and_val.1.const_mul (max BΦ 0)).mono'
        (hkExtMeas.aestronglyMeasurable.mul
          (hΦCD.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkExtNN q.1 q.2), abs_of_nonneg (hΦNN _)]
          have h1 := (hBΦ (t - q.1, x - q.2)).trans (le_max_left _ 0); rw [Real.norm_eq_abs, abs_of_nonneg (hΦNN _)] at h1
          calc k_ext q.1 q.2 * Φ (t - q.1, x - q.2) ≤ k_ext q.1 q.2 * max BΦ 0 := mul_le_mul_of_nonneg_left h1 (hkExtNN q.1 q.2)
            _ = max BΦ 0 * k_ext q.1 q.2 := mul_comm _ _)
    have hIntM : Integrable (fun q : ℝ × ℝ => m_ext q.1 q.2 * Φ (t - q.1, x - q.2)) volume := by
      obtain ⟨BΦ, hBΦ⟩ := hΦComp.exists_bound_of_continuous hΦCD.continuous
      refine (hmExtInt.abs.const_mul (max BΦ 0)).mono'
        (hmExtMeas.aestronglyMeasurable.mul
          (hΦCD.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦNN _)]
          have h1 := (hBΦ (t - q.1, x - q.2)).trans (le_max_left _ 0); rw [Real.norm_eq_abs, abs_of_nonneg (hΦNN _)] at h1
          calc |m_ext q.1 q.2| * Φ (t - q.1, x - q.2) ≤ |m_ext q.1 q.2| * max BΦ 0 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = max BΦ 0 * |m_ext q.1 q.2| := mul_comm _ _)
    have hIntR : Integrable (fun q : ℝ × ℝ => ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) volume := by
      rw [Measure.volume_eq_prod]; exact hρMollSliceInt t x
    have hInt12 : Integrable (fun q : ℝ × ℝ => c ^ 2 * (ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) -
        2 * c * (m_ext q.1 q.2 * Φ (t - q.1, x - q.2))) volume :=
      (hIntR.const_mul (c ^ 2)).sub (hIntM.const_mul (2 * c))
    rw [hρMollEq, hmMollEq]
    dsimp only [K_moll]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hIntR.const_mul _) (hIntM.const_mul _),
      ← integral_add hInt12 hIntK]
    refine integral_nonneg fun q => ?_
    have hEq : c ^ 2 * (ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) -
        2 * c * (m_ext q.1 q.2 * Φ (t - q.1, x - q.2)) + k_ext q.1 q.2 * Φ (t - q.1, x - q.2) =
        (c ^ 2 * ρ_ext q.1 q.2 - 2 * c * m_ext q.1 q.2 + k_ext q.1 q.2) * Φ (t - q.1, x - q.2) := by ring
    rw [hEq]; exact mul_nonneg (hQuadExt c q.1 q.2) (hΦNN _)
  have hCSMoll (t x : ℝ) : (m_moll t x) ^ 2 ≤ ρ_moll t x * K_moll t x := by
    by_cases hρ0 : ρ_moll t x = 0
    · have hm0 : m_moll t x = 0 := by
        by_contra hne
        have h1 := hQuadMoll ((K_moll t x + 1) / (2 * m_moll t x)) t x
        rw [hρ0, mul_zero, zero_sub] at h1
        have hEq : -(2 * ((K_moll t x + 1) / (2 * m_moll t x)) * m_moll t x) + K_moll t x = -1 := by
          field_simp [hne]; ring
        linarith only [h1, hEq]
      rw [hρ0, hm0]; norm_num
    · have hρPos : 0 < ρ_moll t x := lt_of_le_of_ne (hρMollNN t x) (Ne.symm hρ0)
      have h1 := hQuadMoll (m_moll t x / ρ_moll t x) t x
      have hEq : (m_moll t x / ρ_moll t x) ^ 2 * ρ_moll t x - 2 * (m_moll t x / ρ_moll t x) * m_moll t x + K_moll t x =
          (ρ_moll t x * K_moll t x - (m_moll t x) ^ 2) / ρ_moll t x := by
        field_simp [hρPos.ne']; ring
      rw [hEq, div_nonneg_iff] at h1
      rcases h1 with ⟨hNum, _⟩ | ⟨_, hNeg⟩
      · linarith only [hNum]
      · linarith only [hρPos, hNeg]
  -- Step 3: Smooth positive density floor `ρ_fin`, `m_fin`, `D = ρ_fin + (1 - χ) > 0`, `u_fin = m_fin / D`!
  let bfBump := floorBump R_base hRbPos
  let χBump := innerCutoffBump R_base hRbPos
  let χ : ℝ → ℝ := fun x => χBump x
  have hbfCD : ContDiff ℝ (⊤ : ℕ∞) b_floor := bfBump.contDiff_normed (n := (⊤ : ℕ∞))
  have hbfNN (x : ℝ) : 0 ≤ b_floor x := bfBump.nonneg_normed x
  have hbfInt1 : (∫ x : ℝ, b_floor x) = 1 := bfBump.integral_normed
  have hbfSupp (x : ℝ) (hx : R_base + 3 < |x|) : b_floor x = 0 := by
    by_contra hne
    have hMem : x ∈ Function.support (bfBump.normed volume) := hne
    rw [bfBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hMem
    dsimp only [bfBump, floorBump] at hMem; linarith
  have hbfPos (x : ℝ) (hx : |x| < R_base + 3) : 0 < b_floor x := by
    have hMem : x ∈ Function.support (bfBump.normed volume) := by
      rw [bfBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]; exact hx
    exact lt_of_le_of_ne (hbfNN x) (Ne.symm hMem)
  have hχCD : ContDiff ℝ (⊤ : ℕ∞) χ := χBump.contDiff (n := (⊤ : ℕ∞))
  have hχ01 (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨χBump.nonneg, χBump.le_one⟩
  have hχOne (x : ℝ) (hx : |x| ≤ R_base + 1) : χ x = 1 :=
    χBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, χBump, innerCutoffBump] using hx)
  have hχZero (x : ℝ) (hx : R_base + 2 ≤ |x|) : χ x = 0 := by
    by_contra hne
    have hMem : x ∈ Function.support χBump := hne
    rw [χBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hMem
    dsimp only [χBump, innerCutoffBump] at hMem; linarith
  let ρ_fin (t x : ℝ) : ℝ := (1 - σ) * ρ_moll t x + σ * M * b_floor x
  let m_fin (t x : ℝ) : ℝ := (1 - σ) * m_moll t x
  let D (t x : ℝ) : ℝ := ρ_fin t x + (1 - χ x)
  let u_fin (t x : ℝ) : ℝ := m_fin t x / D t x
  have hρFinNN (t x : ℝ) : 0 ≤ ρ_fin t x :=
    add_nonneg (mul_nonneg (by linarith) (hρMollNN t x)) (mul_nonneg (mul_nonneg hσ0.le hM0.le) (hbfNN x))
  have hDPos (t x : ℝ) : 0 < D t x := by
    by_cases hx : |x| < R_base + 2
    · have h1 : 0 < σ * M * b_floor x := mul_pos (mul_pos hσ0 hM0) (hbfPos x (by linarith))
      have h2 : 0 ≤ (1 - σ) * ρ_moll t x := mul_nonneg (by linarith) (hρMollNN t x)
      have h3 : 0 ≤ 1 - χ x := sub_nonneg.mpr (hχ01 x).2
      dsimp only [D, ρ_fin]; linarith only [h1, h2, h3]
    · rw [show D t x = ρ_fin t x + (1 - χ x) from rfl, hχZero x (le_of_not_gt hx), sub_zero]
      linarith [hρFinNN t x]
  have hρFinCD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ρ_fin) :=
    (contDiff_const.mul hρMollCD).add (contDiff_const.mul (hbfCD.comp contDiff_snd))
  have hmFinCD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry m_fin) := contDiff_const.mul hmMollCD
  have hDCD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry D) :=
    hρFinCD.add (contDiff_const.sub (hχCD.comp contDiff_snd))
  have huFinCD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u_fin) :=
    hmFinCD.div hDCD fun p => (hDPos p.1 p.2).ne'
  have hρuEq (t x : ℝ) : ρ_fin t x * u_fin t x = m_fin t x := by
    by_cases hx : |x| ≤ R_base + 1
    · have hDeq : D t x = ρ_fin t x := by dsimp only [D]; rw [hχOne x hx, sub_self, add_zero]
      have hρPos : 0 < ρ_fin t x := hDeq ▸ hDPos t x
      dsimp only [u_fin]; rw [hDeq, mul_div_cancel₀ _ hρPos.ne']
    · have hm0 : m_moll t x = 0 := hmMollSupp t x (lt_of_not_ge hx)
      dsimp only [u_fin, m_fin]; rw [hm0, mul_zero, zero_div, mul_zero]
  have hρFinSupp (t x : ℝ) (hx : R₀ < |x|) : ρ_fin t x = 0 := by
    dsimp only [R₀] at hx
    dsimp only [ρ_fin]
    rw [hρMollSupp t x (by linarith), hbfSupp x (by linarith), mul_zero, mul_zero, add_zero]
  have huFinSupp (t x : ℝ) (hx : R₀ < |x|) : u_fin t x = 0 := by
    dsimp only [R₀] at hx
    dsimp only [u_fin, m_fin]
    rw [hmMollSupp t x (by linarith), mul_zero, zero_div]
  have hρFinMass (t : ℝ) : (∫ x : ℝ, ρ_fin t x) = M := by
    have hI1 : Integrable (fun x => (1 - σ) * ρ_moll t x) volume :=
      (integrable_of_continuous_supp (by linarith : 0 ≤ R_base + 1)
        (hρMollCD.continuous.comp (continuous_const.prodMk continuous_id)) (hρMollSupp t)).const_mul _
    have hI2 : Integrable (fun x => σ * M * b_floor x) volume :=
      (integrable_of_continuous_supp (by linarith : 0 ≤ R_base + 3) hbfCD.continuous hbfSupp).const_mul _
    dsimp only [ρ_fin]
    rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul, hρMollMass t, hbfInt1]
    ring
  have hFinContEq (t : ℝ) (x : ℝ) :
      deriv (fun s => ρ_fin s x) t + deriv (fun y => ρ_fin t y * u_fin t y) x = 0 := by
    have hEq1 : deriv (fun s => ρ_fin s x) t = (1 - σ) * deriv (fun s => ρ_moll s x) t := by
      have hD := (((hρMollCD.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) t).hasDerivAt.const_mul (1 - σ)).add_const (σ * M * b_floor x)
      exact hD.deriv
    have hEq2 : deriv (fun y => ρ_fin t y * u_fin t y) x = (1 - σ) * deriv (m_moll t) x := by
      have hFun : (fun y => ρ_fin t y * u_fin t y) = fun y => (1 - σ) * m_moll t y := funext (hρuEq t)
      rw [hFun]
      exact deriv_const_mul (1 - σ) ((hmMollCD.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x)
    rw [hEq1, hEq2, ← mul_add, hMollContEq t x, mul_zero]
  let flow : SmoothHydroFlow M R₀ :=
    { ρ := ρ_fin
      u := u_fin
      hM := hM0
      hR₀ := hR₀1
      hρ_smooth := hρFinCD
      hu_smooth := huFinCD
      hρ_nonneg := hρFinNN
      hρ_supp := hρFinSupp
      hu_supp := huFinSupp
      hρ_mass := fun t _ => hρFinMass t
      hContEq := fun t _ x => hFinContEq t x }
  -- Step 4: Kinetic energy bound `(1 / 2) ∫₀¹ ∫ u_fin² ρ_fin ≤ α⁻¹ * K`!
  have hKinBound : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (flow.u t x) ^ 2 * flow.ρ t x) ≤ α⁻¹ * K := by
    have hPtKin (t x : ℝ) : (flow.u t x) ^ 2 * flow.ρ t x ≤ K_moll t x := by
      by_cases hx : |x| ≤ R_base + 1
      · have hDeq : D t x = ρ_fin t x := by dsimp only [D]; rw [hχOne x hx, sub_self, add_zero]
        have hρPos : 0 < ρ_fin t x := hDeq ▸ hDPos t x
        have hEq : (flow.u t x) ^ 2 * flow.ρ t x = (1 - σ) ^ 2 * (m_moll t x) ^ 2 / ρ_fin t x := by
          change (m_fin t x / D t x) ^ 2 * ρ_fin t x = _
          rw [hDeq]; dsimp only [m_fin]; field_simp [hρPos.ne']
        rw [hEq, div_le_iff₀ hρPos]
        have h1 : (1 - σ) ^ 2 * (m_moll t x) ^ 2 ≤ (1 - σ) ^ 2 * (ρ_moll t x * K_moll t x) :=
          mul_le_mul_of_nonneg_left (hCSMoll t x) (sq_nonneg _)
        have h2 : (1 - σ) * ρ_moll t x ≤ ρ_fin t x := by
          dsimp only [ρ_fin]; linarith [mul_nonneg (mul_nonneg hσ0.le hM0.le) (hbfNN x)]
        have h3 : (1 - σ) ^ 2 * (ρ_moll t x * K_moll t x) ≤ K_moll t x * ((1 - σ) * ρ_moll t x) := by
          have h1s : 1 - σ ≤ 1 := by linarith
          have hNN : 0 ≤ (1 - σ) * (ρ_moll t x * K_moll t x) :=
            mul_nonneg (by linarith) (mul_nonneg (hρMollNN t x) (hKMollNN t x))
          have hLe := mul_le_mul_of_nonneg_right h1s hNN
          linarith only [hLe]
        have h4 : K_moll t x * ((1 - σ) * ρ_moll t x) ≤ K_moll t x * ρ_fin t x :=
          mul_le_mul_of_nonneg_left h2 (hKMollNN t x)
        linarith only [h1, h3, h4]
      · have hu0 : flow.u t x = 0 := by
          change m_fin t x / D t x = 0; dsimp only [m_fin]; rw [hmMollSupp t x (lt_of_not_ge hx), mul_zero, zero_div]
        rw [hu0, zero_pow (by norm_num), zero_mul]; exact hKMollNN t x
    -- Global integrability & Tonelli integral of `K_moll`: `∫_ℝ ∫_ℝ K_moll = ∫ k_ext ≤ 2 α⁻¹ K`!
    have hKProdInt : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k_ext p.2.1 p.2.2 * Φ (p.1.1 - p.2.1, p.1.2 - p.2.2))
        (volume.prod volume) := by
      have hMeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k_ext p.2.1 p.2.2 * Φ (p.1.1 - p.2.1, p.1.2 - p.2.2))
          (volume.prod volume) :=
        (hkExtMeas.comp measurable_snd).aestronglyMeasurable.mul
          (hΦCD.continuous.comp ((continuous_fst.comp continuous_fst |>.sub (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst |>.sub (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
      have hΦInt : Integrable Φ volume := hΦCD.continuous.integrable_of_hasCompactSupport hΦComp
      refine (integrable_prod_iff' hMeas).mpr ⟨ae_of_all _ fun q => ?_, ?_⟩
      · have hEq : (fun p : ℝ × ℝ => k_ext q.1 q.2 * Φ (p.1 - q.1, p.2 - q.2)) =
            fun p => k_ext q.1 q.2 * Φ (p - q) := rfl
        rw [hEq]; exact (hΦInt.comp_sub_right q).const_mul _
      · have hEq (q : ℝ × ℝ) : (∫ p : ℝ × ℝ, ‖k_ext q.1 q.2 * Φ (p.1 - q.1, p.2 - q.2)‖) = k_ext q.1 q.2 := by
          have h1 : (fun p : ℝ × ℝ => ‖k_ext q.1 q.2 * Φ (p.1 - q.1, p.2 - q.2)‖) =
              fun p => k_ext q.1 q.2 * Φ (p - q) := funext fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hkExtNN q.1 q.2) (hΦNN _))]; rfl
          rw [h1, integral_const_mul, integral_sub_right_eq_self Φ q, hΦInt1, mul_one]
        simp_rw [hEq]; exact hkExtInt_and_val.1
    have hKMollInt : Integrable (Function.uncurry K_moll) volume := hKProdInt.integral_prod_left
    have hKMollTotal : (∫ p : ℝ × ℝ, K_moll p.1 p.2) = ∫ q : ℝ × ℝ, k_ext q.1 q.2 := by
      change (∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, k_ext q.1 q.2 * Φ (p.1 - q.1, p.2 - q.2)) = _
      rw [integral_integral_swap (f := fun (p q : ℝ × ℝ) => k_ext q.1 q.2 * Φ (p.1 - q.1, p.2 - q.2)) hKProdInt]
      congr 1; funext q
      have hEq : (fun p : ℝ × ℝ => k_ext q.1 q.2 * Φ (p.1 - q.1, p.2 - q.2)) = fun p => k_ext q.1 q.2 * Φ (p - q) := rfl
      rw [hEq, integral_const_mul, integral_sub_right_eq_self Φ q, hΦInt1, mul_one]
    have hKinInt : Integrable (fun p : ℝ × ℝ => (flow.u p.1 p.2) ^ 2 * flow.ρ p.1 p.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      have hKbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₀) R₀) := isCompact_Icc.prod isCompact_Icc
      have hC : Continuous (fun p : ℝ × ℝ => (flow.u p.1 p.2) ^ 2 * flow.ρ p.1 p.2) :=
        (huFinCD.continuous.pow 2).mul hρFinCD.continuous
      have hEq : (fun p : ℝ × ℝ => (flow.u p.1 p.2) ^ 2 * flow.ρ p.1 p.2) =
          fun p => if p.2 ∈ Icc (-R₀) R₀ then (flow.u p.1 p.2) ^ 2 * flow.ρ p.1 p.2 else 0 := funext fun ⟨t, x⟩ => by
        by_cases hx : x ∈ Icc (-R₀) R₀
        · rw [if_pos hx]
        · rw [if_neg hx]
          have hOut : R₀ < |x| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
            rcases hx with h1 | h2; exact Or.inr (by linarith); exact Or.inl h2
          rw [flow.hρ_supp t x hOut, mul_zero]
      obtain ⟨B, hB⟩ := hKbox.exists_bound_of_continuousOn hC.continuousOn
      have hDom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (Icc (-R₀) R₀).indicator (fun _ => max B 0) p.2)
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
        Integrable.mul_prod
          (integrableOn_const (C := (1 : ℝ)) (s := Ioc (0 : ℝ) 1) (hs := measure_Ioc_lt_top.ne))
          (IntegrableOn.integrable_indicator
            (integrableOn_const (C := max B 0) (s := Icc (-R₀) R₀) (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc)
      refine hDom.mono' hC.aestronglyMeasurable ?_
      rw [show (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume : Measure ℝ) =
        (volume.prod volume).restrict (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) by
          rw [← Measure.prod_restrict, Measure.restrict_univ]]
      refine (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun ⟨t, x⟩ htx => ?_
      rw [one_mul]; by_cases hx : x ∈ Icc (-R₀) R₀
      · rw [indicator_of_mem hx]; exact (hB (t, x) ⟨Ioc_subset_Icc_self htx.1, hx⟩).trans (le_max_left _ 0)
      · rw [indicator_of_notMem hx]
        have hOut : R₀ < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
          rcases hx with h1 | h2; exact Or.inr (by linarith); exact Or.inl h2
        rw [flow.hρ_supp t x hOut, mul_zero, norm_zero]
    have hKinTotal : (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (flow.u t x) ^ 2 * flow.ρ t x) ≤ 2 * α⁻¹ * K := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_prod _ hKinInt,
        show (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume : Measure ℝ) =
          volume.restrict (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
      calc (∫ p in Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (flow.u p.1 p.2) ^ 2 * flow.ρ p.1 p.2)
          ≤ ∫ p in Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), K_moll p.1 p.2 :=
            setIntegral_mono_on (by rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]; exact hKinInt)
              hKMollInt.integrableOn (measurableSet_Ioc.prod MeasurableSet.univ) fun p _ => hPtKin p.1 p.2
        _ ≤ ∫ p : ℝ × ℝ, K_moll p.1 p.2 := setIntegral_le_integral hKMollInt (ae_of_all _ fun p => hKMollNN p.1 p.2)
        _ = ∫ q : ℝ × ℝ, k_ext q.1 q.2 := hKMollTotal
        _ ≤ 2 * α⁻¹ * K := hkExtInt_and_val.2
    linarith only [hKinTotal]
  -- Step 5: Cubic energy bound `∫₀¹ ∫ ρ_fin³ ≤ ∫₀¹ ∫ ρ³ + 5 h B_end² M + σ M³ ∫ b_floor³`!
  have hCubeBound : (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (flow.ρ t x) ^ 3) ≤
      (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) +
      5 * h * B_end ^ 2 * M + σ * M ^ 3 * (∫ x : ℝ, (b_floor x) ^ 3) := by
    -- Elementary cubic convexity: `((1 - σ) a + σ b)³ ≤ (1 - σ) a³ + σ b³` for `a, b ≥ 0, σ ∈ [0, 1]`
    have hCubeConv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
        ((1 - σ) * a + σ * b) ^ 3 ≤ (1 - σ) * a ^ 3 + σ * b ^ 3 := by
      have hEq : (1 - σ) * a ^ 3 + σ * b ^ 3 - ((1 - σ) * a + σ * b) ^ 3 =
          σ * (1 - σ) * (a - b) ^ 2 * ((2 - σ) * a + (1 + σ) * b) := by ring
      have hNN : 0 ≤ σ * (1 - σ) * (a - b) ^ 2 * ((2 - σ) * a + (1 + σ) * b) := by
        have h1 : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
        have h2 : 0 ≤ (2 - σ) * a + (1 + σ) * b := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg (by linarith) hb)
        exact mul_nonneg (mul_nonneg h1 (sq_nonneg _)) h2
      linarith only [hEq, hNN]
    -- Integrability of `ρ_ext³` on `[-r, 1 + r] × ℝ` and exact bound on `∫_{[-r, 1 + r] × ℝ} ρ_ext³`!
    let S_box : Set (ℝ × ℝ) := Icc (-r) (1 + r) ×ˢ (univ : Set ℝ)
    have hEndCubeLe {f : ℝ → ℝ} (hfInt : Integrable f volume) (hfB : ∀ x, 0 ≤ f x ∧ f x ≤ B_end)
        (hfMass : (∫ x : ℝ, f x) = M) :
        Integrable (fun x : ℝ => (f x) ^ 3) volume ∧ (∫ x : ℝ, (f x) ^ 3) ≤ B_end ^ 2 * M := by
      have hI : Integrable (fun x : ℝ => (f x) ^ 3) volume :=
        (hfInt.const_mul (B_end ^ 2)).mono' (hfInt.aestronglyMeasurable.pow 3) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hfB x).1]
          have hSq : (f x) ^ 2 ≤ B_end ^ 2 := pow_le_pow_left₀ (hfB x).1 (hfB x).2 2
          calc (f x) ^ 3 = (f x) ^ 2 * f x := by ring
            _ ≤ B_end ^ 2 * f x := mul_le_mul_of_nonneg_right hSq (hfB x).1)
      refine ⟨hI, ?_⟩
      calc (∫ x : ℝ, (f x) ^ 3) ≤ ∫ x : ℝ, B_end ^ 2 * f x :=
            integral_mono hI (hfInt.const_mul _) fun x => by
              have hSq : (f x) ^ 2 ≤ B_end ^ 2 := pow_le_pow_left₀ (hfB x).1 (hfB x).2 2
              calc (f x) ^ 3 = (f x) ^ 2 * f x := by ring
                _ ≤ B_end ^ 2 * f x := mul_le_mul_of_nonneg_right hSq (hfB x).1
        _ = B_end ^ 2 * M := by rw [integral_const_mul, hfMass]
    have hρ₀C := hEndCubeLe hρ₀Int hρ₀Bnd hρ₀Mass
    have hρ₁C := hEndCubeLe hρ₁Int hρ₁Bnd hρ₁Mass
    have hMidC := hAffChange (F := fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3) (hρMeas.pow_const 3) hCubeInt
    have hBoxCubeInt : Integrable (S_box.indicator fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) volume ∧
        (∫ q : ℝ × ℝ, S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q) ≤
          (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) + 5 * h * B_end ^ 2 * M := by
      -- Decompose `S_box` into `[-r, 2h] × ℝ`, `(2h, 1 - 2h) × ℝ`, `[1 - 2h, 1 + r] × ℝ`!
      let A1 : Set (ℝ × ℝ) := Icc (-r) (2 * h) ×ˢ (univ : Set ℝ)
      let A2 : Set (ℝ × ℝ) := Ioo (2 * h) (1 - 2 * h) ×ˢ (univ : Set ℝ)
      let A3 : Set (ℝ × ℝ) := Icc (1 - 2 * h) (1 + r) ×ˢ (univ : Set ℝ)
      have hI1 : Integrable (A1.indicator fun q : ℝ × ℝ => (ρ₀ q.2) ^ 3) volume := by
        rw [Measure.volume_eq_prod]
        have hEq : A1.indicator (fun q : ℝ × ℝ => (ρ₀ q.2) ^ 3) =
            fun q => (Icc (-r) (2 * h)).indicator (fun _ => (1 : ℝ)) q.1 * (ρ₀ q.2) ^ 3 := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Icc (-r) (2 * h)
          · rw [indicator_of_mem (show (s, y) ∈ A1 from ⟨hs, mem_univ _⟩), indicator_of_mem hs, one_mul]
          · have hOut : (s, y) ∉ A1 := fun hp => hs hp.1
            rw [indicator_of_notMem hOut, indicator_of_notMem hs, zero_mul]
        rw [hEq]
        exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mul_prod hρ₀C.1
      have hI3 : Integrable (A3.indicator fun q : ℝ × ℝ => (ρ₁ q.2) ^ 3) volume := by
        rw [Measure.volume_eq_prod]
        have hEq : A3.indicator (fun q : ℝ × ℝ => (ρ₁ q.2) ^ 3) =
            fun q => (Icc (1 - 2 * h) (1 + r)).indicator (fun _ => (1 : ℝ)) q.1 * (ρ₁ q.2) ^ 3 := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Icc (1 - 2 * h) (1 + r)
          · rw [indicator_of_mem (show (s, y) ∈ A3 from ⟨hs, mem_univ _⟩), indicator_of_mem hs, one_mul]
          · have hOut : (s, y) ∉ A3 := fun hp => hs hp.1
            rw [indicator_of_notMem hOut, indicator_of_notMem hs, zero_mul]
        rw [hEq]
        exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mul_prod hρ₁C.1
      have hSumEq : (S_box.indicator fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) =
          fun q => A1.indicator (fun q : ℝ × ℝ => (ρ₀ q.2) ^ 3) q +
            (if q.1 ∈ Ioo (2 * h) (1 - 2 * h) then (ρ (τ q.1) q.2) ^ 3 else 0) +
            A3.indicator (fun q : ℝ × ℝ => (ρ₁ q.2) ^ 3) q := by
        funext ⟨s, y⟩
        by_cases hs : s ∈ Icc (-r) (1 + r)
        · rw [indicator_of_mem (show (s, y) ∈ S_box from ⟨hs, mem_univ _⟩)]
          by_cases h1 : s ≤ 2 * h
          · have hIn1 : (s, y) ∈ A1 := ⟨⟨hs.1, h1⟩, mem_univ _⟩
            have hNot2 : s ∉ Ioo (2 * h) (1 - 2 * h) := fun hm => not_lt_of_ge h1 hm.1
            have hNot3 : (s, y) ∉ A3 := fun hm => by linarith [hm.1.1]
            rw [indicator_of_mem hIn1, if_neg hNot2, indicator_of_notMem hNot3, add_zero, add_zero]
            dsimp only [ρ_ext]; rw [if_pos h1]
          · by_cases h2 : s < 1 - 2 * h
            · have hNot1 : (s, y) ∉ A1 := fun hm => h1 hm.1.2
              have hIn2 : s ∈ Ioo (2 * h) (1 - 2 * h) := ⟨lt_of_not_ge h1, h2⟩
              have hNot3 : (s, y) ∉ A3 := fun hm => not_le_of_gt h2 hm.1.1
              rw [indicator_of_notMem hNot1, if_pos hIn2, indicator_of_notMem hNot3, zero_add, add_zero]
              dsimp only [ρ_ext]; rw [if_neg h1, if_pos h2]
            · have hNot1 : (s, y) ∉ A1 := fun hm => h1 hm.1.2
              have hNot2 : s ∉ Ioo (2 * h) (1 - 2 * h) := fun hm => h2 hm.2
              have hIn3 : (s, y) ∈ A3 := ⟨⟨le_of_not_gt h2, hs.2⟩, mem_univ _⟩
              rw [indicator_of_notMem hNot1, if_neg hNot2, indicator_of_mem hIn3, zero_add, zero_add]
              dsimp only [ρ_ext]; rw [if_neg h1, if_neg h2]
        · have hNot1 : (s, y) ∉ A1 := fun hm => hs ⟨hm.1.1, hm.1.2.trans (by dsimp only [r]; linarith)⟩
          have hNot2 : s ∉ Ioo (2 * h) (1 - 2 * h) := fun hm => hs ⟨by dsimp only [r]; linarith [hm.1], by dsimp only [r]; linarith [hm.2]⟩
          have hNot3 : (s, y) ∉ A3 := fun hm => hs ⟨by dsimp only [r]; linarith [hm.1.1], hm.1.2⟩
          have hOut : (s, y) ∉ Icc (-r) (1 + r) ×ˢ (univ : Set ℝ) := fun hp => hs hp.1
          rw [indicator_of_notMem hOut, indicator_of_notMem hNot1, if_neg hNot2, indicator_of_notMem hNot3,
            add_zero, add_zero]
      have hI12 : Integrable (fun q : ℝ × ℝ => A1.indicator (fun q : ℝ × ℝ => (ρ₀ q.2) ^ 3) q +
          (if q.1 ∈ Ioo (2 * h) (1 - 2 * h) then (ρ (τ q.1) q.2) ^ 3 else 0)) volume := hI1.add hMidC.1
      refine ⟨by rw [hSumEq]; exact hI12.add hI3, ?_⟩
      rw [hSumEq, integral_add hI12 hI3, integral_add hI1 hMidC.1, hMidC.2]
      have hV1 : (∫ q : ℝ × ℝ, A1.indicator (fun q : ℝ × ℝ => (ρ₀ q.2) ^ 3) q) = (5 / 2 * h) * ∫ y : ℝ, (ρ₀ y) ^ 3 := by
        rw [Measure.volume_eq_prod]
        have hEq : A1.indicator (fun q : ℝ × ℝ => (ρ₀ q.2) ^ 3) =
            fun q => (Icc (-r) (2 * h)).indicator (fun _ => (1 : ℝ)) q.1 * (ρ₀ q.2) ^ 3 := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Icc (-r) (2 * h)
          · rw [indicator_of_mem (show (s, y) ∈ A1 from ⟨hs, mem_univ _⟩), indicator_of_mem hs, one_mul]
          · have hOut : (s, y) ∉ A1 := fun hp => hs hp.1
            rw [indicator_of_notMem hOut, indicator_of_notMem hs, zero_mul]
        rw [hEq]
        rw [integral_prod_mul (f := (Icc (-r) (2 * h)).indicator fun _ => (1 : ℝ)) (g := fun y => (ρ₀ y) ^ 3),
          integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by dsimp only [r]; linarith)]
        dsimp only [r]; ring
      have hV3 : (∫ q : ℝ × ℝ, A3.indicator (fun q : ℝ × ℝ => (ρ₁ q.2) ^ 3) q) = (5 / 2 * h) * ∫ y : ℝ, (ρ₁ y) ^ 3 := by
        rw [Measure.volume_eq_prod]
        have hEq : A3.indicator (fun q : ℝ × ℝ => (ρ₁ q.2) ^ 3) =
            fun q => (Icc (1 - 2 * h) (1 + r)).indicator (fun _ => (1 : ℝ)) q.1 * (ρ₁ q.2) ^ 3 := by
          funext ⟨s, y⟩; by_cases hs : s ∈ Icc (1 - 2 * h) (1 + r)
          · rw [indicator_of_mem (show (s, y) ∈ A3 from ⟨hs, mem_univ _⟩), indicator_of_mem hs, one_mul]
          · have hOut : (s, y) ∉ A3 := fun hp => hs hp.1
            rw [indicator_of_notMem hOut, indicator_of_notMem hs, zero_mul]
        rw [hEq]
        rw [integral_prod_mul (f := (Icc (1 - 2 * h) (1 + r)).indicator fun _ => (1 : ℝ)) (g := fun y => (ρ₁ y) ^ 3),
          integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by dsimp only [r]; linarith)]
        dsimp only [r]; ring
      have hVMid : α * (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (ρ p.1 p.2) ^ 3) ≤
          ∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3 := by
        have hEqInt : (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (ρ p.1 p.2) ^ 3) =
            ∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3 := by
          have hP : Integrable (fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
            rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hCubeInt
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
            integral_prod _ hP, intervalIntegral.integral_of_le zero_le_one,
            setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        rw [hEqInt]
        have hNN : 0 ≤ ∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3 :=
          intervalIntegral.integral_nonneg zero_le_one fun t _ => integral_nonneg fun x => pow_nonneg (hρNN t x) 3
        calc α * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3)
            ≤ 1 * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) := mul_le_mul_of_nonneg_right hαLe1 hNN
          _ = ∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3 := one_mul _
      rw [hV1, hV3]
      have hB1 := mul_le_mul_of_nonneg_left hρ₀C.2 (show 0 ≤ 5 / 2 * h by positivity)
      have hB3 := mul_le_mul_of_nonneg_left hρ₁C.2 (show 0 ≤ 5 / 2 * h by positivity)
      linarith only [hB1, hB3, hVMid]
    -- Jensen for `ρ_moll³` on `[0, 1] × ℝ` via elementary `(a - c)² (a + 2c) ≥ 0`!
    let C_moll (t x : ℝ) : ℝ :=
      ∫ q : ℝ × ℝ, S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (t - q.1, x - q.2)
    have hCMollNN (t x : ℝ) : 0 ≤ C_moll t x :=
      integral_nonneg fun q => mul_nonneg (indicator_nonneg (fun _ _ => pow_nonneg (hρExtNN _ _) 3) _) (hΦNN _)
    have hJensen (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : (ρ_moll t x) ^ 3 ≤ C_moll t x := by
      let c : ℝ := ρ_moll t x
      have hc0 : 0 ≤ c := hρMollNN t x
      have hInt3 : Integrable (fun q : ℝ × ℝ => S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (t - q.1, x - q.2)) volume := by
        obtain ⟨BΦ, hBΦ⟩ := hΦComp.exists_bound_of_continuous hΦCD.continuous
        refine (hBoxCubeInt.1.const_mul (max BΦ 0)).mono'
          (((hρExtMeas.pow_const 3).indicator (measurableSet_Icc.prod MeasurableSet.univ)).aestronglyMeasurable.mul
            (hΦCD.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable)
          (ae_of_all _ fun q => by
            have hNN := indicator_nonneg (s := S_box) (f := fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) (fun _ _ => pow_nonneg (hρExtNN _ _) 3) q
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hNN, abs_of_nonneg (hΦNN _)]
            have h1 := (hBΦ (t - q.1, x - q.2)).trans (le_max_left _ 0); rw [Real.norm_eq_abs, abs_of_nonneg (hΦNN _)] at h1
            calc _ ≤ S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * max BΦ 0 := mul_le_mul_of_nonneg_left h1 hNN
              _ = max BΦ 0 * S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q := mul_comm _ _)
      have hInt1 : Integrable (fun q : ℝ × ℝ => ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) volume := by
        rw [Measure.volume_eq_prod]; exact hρMollSliceInt t x
      have hIntΦ : Integrable (fun q : ℝ × ℝ => Φ (t - q.1, x - q.2)) volume := by
        have hEq : (fun q : ℝ × ℝ => Φ (t - q.1, x - q.2)) = fun q => Φ ((t, x) - q) := rfl
        rw [hEq]; exact (hΦCD.continuous.integrable_of_hasCompactSupport hΦComp).comp_sub_left (t, x)
      have hInt12 : Integrable (fun q : ℝ × ℝ =>
          S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (t - q.1, x - q.2) -
          (3 * c ^ 2) * (ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2))) volume :=
        hInt3.sub (hInt1.const_mul _)
      have hDiffNN : 0 ≤ C_moll t x - 3 * c ^ 2 * c + 2 * c ^ 3 := by
        have hEq1 : C_moll t x - 3 * c ^ 2 * c + 2 * c ^ 3 =
            ∫ q : ℝ × ℝ, (S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (t - q.1, x - q.2) -
              (3 * c ^ 2) * (ρ_ext q.1 q.2 * Φ (t - q.1, x - q.2)) +
              (2 * c ^ 3) * Φ (t - q.1, x - q.2)) := by
          rw [integral_add hInt12 (hIntΦ.const_mul _), integral_sub hInt3 (hInt1.const_mul _),
            integral_const_mul, integral_const_mul, ← hρMollEq]
          have hΦ1 : (∫ q : ℝ × ℝ, Φ (t - q.1, x - q.2)) = 1 := by
            have hEq : (fun q : ℝ × ℝ => Φ (t - q.1, x - q.2)) = fun q => Φ ((t, x) - q) := rfl
            rw [hEq, integral_sub_left_eq_self Φ volume (t, x), hΦInt1]
          rw [hΦ1]; dsimp only [C_moll, c]; ring
        rw [hEq1]
        refine integral_nonneg fun ⟨s, y⟩ => ?_
        by_cases hs : |t - s| < r
        · have hsBox : (s, y) ∈ S_box := ⟨⟨by rw [abs_lt] at hs; linarith [ht.1], by rw [abs_lt] at hs; linarith [ht.2]⟩, mem_univ _⟩
          rw [indicator_of_mem hsBox]
          have hAlg : (ρ_ext s y) ^ 3 * Φ (t - s, x - y) - 3 * c ^ 2 * (ρ_ext s y * Φ (t - s, x - y)) +
              2 * c ^ 3 * Φ (t - s, x - y) =
              ((ρ_ext s y - c) ^ 2 * (ρ_ext s y + 2 * c)) * Φ (t - s, x - y) := by ring
          rw [hAlg]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hρExtNN s y, hc0])) (hΦNN _)
        · rw [hΦSupp (t - s, x - y) (Or.inl (le_of_not_gt hs))]; ring_nf; exact le_rfl
      dsimp only [c] at hDiffNN; linarith only [hDiffNN]
    -- Integrate `C_moll` via Tonelli!
    have hCProdInt : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) p.2 * Φ (p.1.1 - p.2.1, p.1.2 - p.2.2))
        (volume.prod volume) := by
      have hMeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) p.2 * Φ (p.1.1 - p.2.1, p.1.2 - p.2.2))
          (volume.prod volume) :=
        (((hρExtMeas.pow_const 3).indicator (measurableSet_Icc.prod MeasurableSet.univ)).comp measurable_snd).aestronglyMeasurable.mul
          (hΦCD.continuous.comp ((continuous_fst.comp continuous_fst |>.sub (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst |>.sub (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
      have hΦInt : Integrable Φ volume := hΦCD.continuous.integrable_of_hasCompactSupport hΦComp
      refine (integrable_prod_iff' hMeas).mpr ⟨ae_of_all _ fun q => ?_, ?_⟩
      · have hEq : (fun p : ℝ × ℝ => S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p.1 - q.1, p.2 - q.2)) =
            fun p => S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p - q) := rfl
        rw [hEq]; exact (hΦInt.comp_sub_right q).const_mul _
      · have hEq (q : ℝ × ℝ) : (∫ p : ℝ × ℝ, ‖S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p.1 - q.1, p.2 - q.2)‖) =
            S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q := by
          have hNN := indicator_nonneg (s := S_box) (f := fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) (fun _ _ => pow_nonneg (hρExtNN _ _) 3) q
          have h1 : (fun p : ℝ × ℝ => ‖S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p.1 - q.1, p.2 - q.2)‖) =
              fun p => S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p - q) := funext fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hNN (hΦNN _))]; rfl
          rw [h1, integral_const_mul, integral_sub_right_eq_self Φ q, hΦInt1, mul_one]
        simp_rw [hEq]; exact hBoxCubeInt.1
    have hCMollInt : Integrable (Function.uncurry C_moll) volume := hCProdInt.integral_prod_left
    have hCMollTotal : (∫ p : ℝ × ℝ, C_moll p.1 p.2) =
        ∫ q : ℝ × ℝ, S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q := by
      change (∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p.1 - q.1, p.2 - q.2)) = _
      rw [integral_integral_swap (f := fun (p q : ℝ × ℝ) => S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p.1 - q.1, p.2 - q.2)) hCProdInt]
      congr 1; funext q
      have hEq : (fun p : ℝ × ℝ => S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p.1 - q.1, p.2 - q.2)) =
          fun p => S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q * Φ (p - q) := rfl
      rw [hEq, integral_const_mul, integral_sub_right_eq_self Φ q, hΦInt1, mul_one]
    have hMoll3Int : Integrable (fun p : ℝ × ℝ => (ρ_moll p.1 p.2) ^ 3) ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      have hKbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-(R_base + 1)) (R_base + 1)) := isCompact_Icc.prod isCompact_Icc
      have hC : Continuous (fun p : ℝ × ℝ => (ρ_moll p.1 p.2) ^ 3) := hρMollCD.continuous.pow 3
      obtain ⟨B, hB⟩ := hKbox.exists_bound_of_continuousOn hC.continuousOn
      have hDom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (Icc (-(R_base + 1)) (R_base + 1)).indicator (fun _ => max B 0) p.2)
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
        Integrable.mul_prod
          (integrableOn_const (C := (1 : ℝ)) (s := Ioc (0 : ℝ) 1) (hs := measure_Ioc_lt_top.ne))
          (IntegrableOn.integrable_indicator
            (integrableOn_const (C := max B 0) (s := Icc (-(R_base + 1)) (R_base + 1)) (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc)
      refine hDom.mono' hC.aestronglyMeasurable ?_
      rw [show (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume : Measure ℝ) =
        (volume.prod volume).restrict (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) by
          rw [← Measure.prod_restrict, Measure.restrict_univ]]
      refine (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun ⟨t, x⟩ htx => ?_
      rw [one_mul]; by_cases hx : x ∈ Icc (-(R_base + 1)) (R_base + 1)
      · rw [indicator_of_mem hx]; exact (hB (t, x) ⟨Ioc_subset_Icc_self htx.1, hx⟩).trans (le_max_left _ 0)
      · rw [indicator_of_notMem hx]
        have hOut : R_base + 1 < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
          rcases hx with h1 | h2; exact Or.inr (by linarith); exact Or.inl h2
        rw [hρMollSupp t x hOut, zero_pow (by norm_num), norm_zero]
    have hMollCubeTotal : (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ_moll t x) ^ 3) ≤
        (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) + 5 * h * B_end ^ 2 * M := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_prod _ hMoll3Int,
        show (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume : Measure ℝ) =
          volume.restrict (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
      calc (∫ p in Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (ρ_moll p.1 p.2) ^ 3)
          ≤ ∫ p in Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), C_moll p.1 p.2 :=
            setIntegral_mono_on (by rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]; exact hMoll3Int)
              hCMollInt.integrableOn (measurableSet_Ioc.prod MeasurableSet.univ)
              fun p hp => hJensen p.1 (Ioc_subset_Icc_self hp.1) p.2
        _ ≤ ∫ p : ℝ × ℝ, C_moll p.1 p.2 := setIntegral_le_integral hCMollInt (ae_of_all _ fun p => hCMollNN p.1 p.2)
        _ = ∫ q : ℝ × ℝ, S_box.indicator (fun q : ℝ × ℝ => (ρ_ext q.1 q.2) ^ 3) q := hCMollTotal
        _ ≤ (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) + 5 * h * B_end ^ 2 * M := hBoxCubeInt.2
    have hbf3Int : Integrable (fun x : ℝ => (b_floor x) ^ 3) volume :=
      integrable_of_continuous_supp (by linarith : 0 ≤ R_base + 3) (hbfCD.continuous.pow 3)
        fun x hx => by rw [hbfSupp x hx, zero_pow (by norm_num)]
    have hSliceCube (t : ℝ) : (∫ x : ℝ, (flow.ρ t x) ^ 3) ≤
        (1 - σ) * (∫ x : ℝ, (ρ_moll t x) ^ 3) + σ * M ^ 3 * (∫ x : ℝ, (b_floor x) ^ 3) := by
      have hIfin : Integrable (fun x => (flow.ρ t x) ^ 3) volume :=
        integrable_of_continuous_supp (by linarith : 0 ≤ R₀)
          ((hρFinCD.continuous.comp (continuous_const.prodMk continuous_id)).pow 3)
          fun x hx => by rw [flow.hρ_supp t x hx, zero_pow (by norm_num)]
      have hImoll : Integrable (fun x => (ρ_moll t x) ^ 3) volume :=
        integrable_of_continuous_supp (by linarith : 0 ≤ R_base + 1)
          ((hρMollCD.continuous.comp (continuous_const.prodMk continuous_id)).pow 3)
          fun x hx => by rw [hρMollSupp t x hx, zero_pow (by norm_num)]
      calc (∫ x : ℝ, (flow.ρ t x) ^ 3)
          ≤ ∫ x : ℝ, ((1 - σ) * (ρ_moll t x) ^ 3 + σ * (M * b_floor x) ^ 3) := by
            refine integral_mono hIfin ((hImoll.const_mul _).add (by
              have hEq : (fun x => σ * (M * b_floor x) ^ 3) = fun x => (σ * M ^ 3) * (b_floor x) ^ 3 := funext fun _ => by ring
              rw [hEq]; exact hbf3Int.const_mul _)) fun x => ?_
            change ((1 - σ) * ρ_moll t x + σ * M * b_floor x) ^ 3 ≤ _
            rw [mul_assoc σ M (b_floor x)]
            exact hCubeConv (hρMollNN t x) (mul_nonneg hM0.le (hbfNN x))
        _ = (1 - σ) * (∫ x : ℝ, (ρ_moll t x) ^ 3) + σ * M ^ 3 * (∫ x : ℝ, (b_floor x) ^ 3) := by
            have hEq : (fun x => σ * (M * b_floor x) ^ 3) = fun x => (σ * M ^ 3) * (b_floor x) ^ 3 := funext fun _ => by ring
            rw [integral_add (hImoll.const_mul _) (by rw [hEq]; exact hbf3Int.const_mul _),
              integral_const_mul, hEq, integral_const_mul]
    have hContFin3 : Continuous (fun t : ℝ => ∫ x : ℝ, (flow.ρ t x) ^ 3) := by
      rw [continuous_iff_continuousAt]; intro t₀
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hρFinCD.continuous.pow 3).continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-R₀) R₀)
      refine continuousAt_of_dominated (F := fun t x => (flow.ρ t x) ^ 3)
        (bound := (Icc (-R₀) R₀).indicator fun _ => max B 0)
        (Eventually.of_forall fun t => ((hρFinCD.continuous.comp (continuous_const.prodMk continuous_id)).pow 3).aestronglyMeasurable)
        ?_ ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
        (ae_of_all _ fun x => ((hρFinCD.continuous.comp (continuous_id.prodMk continuous_const)).pow 3).continuousAt)
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      have hDt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Icc (-R₀) R₀
      · rw [indicator_of_mem hx]; exact (hB (t, x) ⟨⟨by linarith [(abs_lt.mp hDt).1], by linarith [(abs_lt.mp hDt).2]⟩, hx⟩).trans (le_max_left _ 0)
      · rw [indicator_of_notMem hx]
        have hOut : R₀ < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
          rcases hx with h1 | h2; exact Or.inr (by linarith); exact Or.inl h2
        rw [flow.hρ_supp t x hOut, zero_pow (by norm_num), norm_zero]
    have hContMoll3 : Continuous (fun t : ℝ => ∫ x : ℝ, (ρ_moll t x) ^ 3) := by
      rw [continuous_iff_continuousAt]; intro t₀
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hρMollCD.continuous.pow 3).continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-(R_base + 1)) (R_base + 1))
      refine continuousAt_of_dominated (F := fun t x => (ρ_moll t x) ^ 3)
        (bound := (Icc (-(R_base + 1)) (R_base + 1)).indicator fun _ => max B 0)
        (Eventually.of_forall fun t => ((hρMollCD.continuous.comp (continuous_const.prodMk continuous_id)).pow 3).aestronglyMeasurable)
        ?_ ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
        (ae_of_all _ fun x => ((hρMollCD.continuous.comp (continuous_id.prodMk continuous_const)).pow 3).continuousAt)
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      have hDt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Icc (-(R_base + 1)) (R_base + 1)
      · rw [indicator_of_mem hx]; exact (hB (t, x) ⟨⟨by linarith [(abs_lt.mp hDt).1], by linarith [(abs_lt.mp hDt).2]⟩, hx⟩).trans (le_max_left _ 0)
      · rw [indicator_of_notMem hx]
        have hOut : R_base + 1 < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
          rcases hx with h1 | h2; exact Or.inr (by linarith); exact Or.inl h2
        rw [hρMollSupp t x hOut, zero_pow (by norm_num), norm_zero]
    have hM3NN : 0 ≤ ∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ_moll t x) ^ 3 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => integral_nonneg fun x => pow_nonneg (hρMollNN t x) 3
    calc (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (flow.ρ t x) ^ 3)
        ≤ ∫ t in (0 : ℝ)..1, ((1 - σ) * (∫ x : ℝ, (ρ_moll t x) ^ 3) + σ * M ^ 3 * (∫ x : ℝ, (b_floor x) ^ 3)) :=
          intervalIntegral.integral_mono_on zero_le_one (hContFin3.intervalIntegrable 0 1)
            (((hContMoll3.intervalIntegrable 0 1).const_mul (1 - σ)).add intervalIntegrable_const) fun t _ => hSliceCube t
      _ = (1 - σ) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ_moll t x) ^ 3) + σ * M ^ 3 * (∫ x : ℝ, (b_floor x) ^ 3) := by
          rw [intervalIntegral.integral_add ((hContMoll3.intervalIntegrable 0 1).const_mul (1 - σ))
            intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 1 * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ_moll t x) ^ 3) + σ * M ^ 3 * (∫ x : ℝ, (b_floor x) ^ 3) :=
          add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) hM3NN) _
      _ ≤ (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) + 5 * h * B_end ^ 2 * M + σ * M ^ 3 * (∫ x : ℝ, (b_floor x) ^ 3) := by
          rw [one_mul]; linarith only [hMollCubeTotal]
  refine ⟨flow, fun x => ?_, fun x => ?_, hKinBound, hCubeBound⟩
  · change (1 - σ) * ρ_moll 0 x + σ * M * b_floor x = _; rw [hρMoll0]
  · change (1 - σ) * ρ_moll 1 x + σ * M * b_floor x = _; rw [hρMoll1]

/-! ### Part 4: Main Smooth Hydrodynamic Flow Approximation Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Smooth Hydrodynamic Flow Approximation (`exists_smoothHydroFlow_approx`)**:
for any `TallBridgeRegularLimit L G H ν` with bounded compactly supported endpoint densities
`ρ₀, ρ₁`, finite cubic integral `ρ³ ∈ L¹`, and finite Benamou–Brenier dual `≤ K`, there exists
a FIXED radius `R₀ ≥ 1` (depending ONLY on `(ν, R_end)`, NOT on `ε, δ_end`) such that for EVERY
`ε > 0` and `δ_end > 0`, there is `flow : SmoothHydroFlow (L^(3/2)) R₀` with:
1. `TallTailApprox δ_end` at both `t = 0` and `t = 1`, and
2. `dysonFlowAction flow ≤ K + (π² / 6) ∫₀¹ ∫ ρ³ + logEnergy ρ₁ - logEnergy ρ₀ + ε`. -/
theorem exists_smoothHydroFlow_approx {L K B_end R_end : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} {ρ₀ ρ₁ : ℝ → ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    (hBend : 0 ≤ B_end) (hRend : 0 ≤ R_end)
    (hρ₀M : Measurable ρ₀) (hρ₁M : Measurable ρ₁)
    (hρ₀WD : ν unitTimeZero = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)))
    (hρ₁WD : ν unitTimeOne = volume.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hρ₀Bnd : ∀ x, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ B_end) (hρ₁Bnd : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ B_end)
    (hρ₀Supp : ∀ x, R_end < |x| → ρ₀ x = 0) (hρ₁Supp : ∀ x, R_end < |x| → ρ₁ x = 0)
    (hCubeInt : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hBB : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν ψ ≤ K) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    let ρ := regularLimitDensity ν
    ∃ R₀ ≥ (1 : ℝ), (∀ x, R₀ < |x| → ρ₀ x = 0 ∧ ρ₁ x = 0) ∧
      ∀ {ε δ_end : ℝ}, 0 < ε → 0 < δ_end →
        ∃ flow : SmoothHydroFlow M R₀,
          TallTailApprox δ_end (fun z => ∫ x in Ici z, flow.ρ 0 x) (fun z => ∫ x in Ici z, ρ₀ x) ∧
          TallTailApprox δ_end (fun z => ∫ x in Ici z, flow.ρ 1 x) (fun z => ∫ x in Ici z, ρ₁ x) ∧
          dysonFlowAction flow ≤
            K + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) +
            logEnergy ρ₁ - logEnergy ρ₀ + ε := by
  intro M ρ
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨_, _, ⟨R_ρ, hRρPos, hρSupp⟩, _, _⟩ := regularLimitDensity_props hL hReg
  obtain ⟨hK0, u, huMeas, hu2Int, huKinLe, hWeakCont⟩ :=
    exists_weakVelocity_of_benamouBrenier hL hReg hBend hRend hρ₀M hρ₁M hρ₀WD hρ₁WD hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hBB
  let R_base : ℝ := max (max R_ρ R_end) 1
  have hRb1 : 1 ≤ R_base := le_max_right _ _
  have hRbPos : 0 < R_base := by linarith
  have hRb_end : R_end ≤ R_base := (le_max_right R_ρ R_end).trans (le_max_left _ _)
  have hRb_ρ : ∀ t x, R_base < |x| → ρ t x = 0 := fun t x hx =>
    hρSupp t x (Or.inr (lt_of_le_of_lt ((le_max_left R_ρ R_end).trans (le_max_left _ _)) hx))
  let R₀ : ℝ := R_base + 4
  refine ⟨R₀, by dsimp only [R₀]; linarith, fun x hx =>
    ⟨hρ₀Supp x (by dsimp only [R₀] at hx; linarith), hρ₁Supp x (by dsimp only [R₀] at hx; linarith)⟩, ?_⟩
  intro ε δ_end hε hδ
  -- Fixed floor bump constants (independent of `h, a, σ`)
  let bfBump := floorBump R_base hRbPos
  let b_floor : ℝ → ℝ := bfBump.normed volume
  have hbfCD : ContDiff ℝ (⊤ : ℕ∞) b_floor := bfBump.contDiff_normed (n := (⊤ : ℕ∞))
  have hbfNN (x : ℝ) : 0 ≤ b_floor x := bfBump.nonneg_normed x
  have hbfInt1 : (∫ x : ℝ, b_floor x) = 1 := bfBump.integral_normed
  have hbfSupp (x : ℝ) (hx : R_base + 3 < |x|) : b_floor x = 0 := by
    by_contra hne
    have hMem : x ∈ Function.support (bfBump.normed volume) := hne
    rw [bfBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hMem
    dsimp only [bfBump, floorBump] at hMem; linarith
  obtain ⟨B_bf0, hBbf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hbfCD.continuous.continuousOn
    (s := Icc (-(R_base + 3)) (R_base + 3))
  let B_bf : ℝ := max B_bf0 0
  have hBbfNN : 0 ≤ B_bf := le_max_right _ _
  have hbfBnd (x : ℝ) : b_floor x ≤ B_bf := by
    by_cases hx : |x| ≤ R_base + 3
    · have h1 := (hBbf0 x (abs_le.mp hx)).trans (le_max_left _ 0)
      rwa [Real.norm_eq_abs, abs_of_nonneg (hbfNN x)] at h1
    · rw [hbfSupp x (lt_of_not_ge hx)]; exact hBbfNN
  let I_bf3 : ℝ := ∫ x : ℝ, (b_floor x) ^ 3
  have hIbf3NN : 0 ≤ I_bf3 := integral_nonneg fun x => pow_nonneg (hbfNN x) 3
  -- Uniform `L^∞` bound `B_tot` for `ρ₀, ρ₁, ρ_fin 0, ρ_fin 1` and log-energy Lipschitz constant `C_log`!
  let B_tot : ℝ := B_end + M * B_bf
  have hBtotNN : 0 ≤ B_tot := by dsimp only [B_tot]; positivity
  let L_log : ℝ := ∫ u in Icc (-(2 * R₀)) (2 * R₀), |Real.log (|u|)|
  have hLlogNN : 0 ≤ L_log := setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
  let C_log : ℝ := B_tot * L_log
  have hClogNN : 0 ≤ C_log := mul_nonneg hBtotNN hLlogNN
  -- Endpoint integrability & mass
  have hEndInt {f : ℝ → ℝ} (hfM : Measurable f) (hfB : ∀ x, 0 ≤ f x ∧ f x ≤ B_end)
      (hfS : ∀ x, R_end < |x| → f x = 0) : Integrable f volume := by
    refine ((integrableOn_const (C := B_end) (s := Icc (-R_end) R_end) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
      hfM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfB x).1]
    by_cases hx : x ∈ Icc (-R_end) R_end
    · rw [indicator_of_mem hx]; exact (hfB x).2
    · rw [indicator_of_notMem hx]
      have hOut : R_end < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
        rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
      rw [hfS x hOut]
  have hρ₀Int : Integrable ρ₀ volume := hEndInt hρ₀M hρ₀Bnd hρ₀Supp
  have hρ₁Int : Integrable ρ₁ volume := hEndInt hρ₁M hρ₁Bnd hρ₁Supp
  have hρ₀Mass : (∫ x : ℝ, ρ₀ x) = M := by
    have hTot := hReg.total unitTimeZero
    rw [hρ₀WD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ₀Int (ae_of_all _ fun x => (hρ₀Bnd x).1)] at hTot
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (hρ₀Bnd x).1) hM0.le).mp hTot
  have hρ₁Mass : (∫ x : ℝ, ρ₁ x) = M := by
    have hTot := hReg.total unitTimeOne
    rw [hρ₁WD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ₁Int (ae_of_all _ fun x => (hρ₁Bnd x).1)] at hTot
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (hρ₁Bnd x).1) hM0.le).mp hTot
  -- Choose explicit small tolerances `η_l1`, `h`, `σ`, `a` (each of the 5 errors ≤ ε / 8)!
  let η_l1 : ℝ := min δ_end (ε / (8 * (C_log + 1)))
  have hηl1Pos : 0 < η_l1 := lt_min hδ (by positivity)
  let h : ℝ := min (1 / 16) (min (ε / (64 * (K + 1))) (ε / (8 * (Real.pi ^ 2 * B_end ^ 2 * M + 1))))
  have hh0 : 0 < h := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hh8 : h < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  let σ : ℝ := min (1 / 4) (min (η_l1 / (4 * M)) (ε / (8 * (Real.pi ^ 2 * M ^ 3 * I_bf3 + 1))))
  have hσ0 : 0 < σ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hσ2 : σ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨a₀, ha₀Pos, ha₀⟩ := moll1D_l1_tendsto hρ₀Int (show 0 < η_l1 / 2 by positivity)
  obtain ⟨a₁, ha₁Pos, ha₁⟩ := moll1D_l1_tendsto hρ₁Int (show 0 < η_l1 / 2 by positivity)
  let a : ℝ := min (1 / 4) (min a₀ a₁)
  have ha0 : 0 < a := lt_min (by norm_num) (lt_min ha₀Pos ha₁Pos)
  have ha2 : a < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨flow, hFlow0, hFlow1, hKin, hCube⟩ :=
    buildSmoothApproxFlow hL hReg hK0 hBend hRend hρ₀M hρ₁M hρ₀WD hρ₁WD hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp
      hCubeInt huMeas hu2Int huKinLe hWeakCont hRb1 hRb_end hRb_ρ hh0 hh8 ha0 ha2 hσ0 hσ2
  -- Helper: endpoint `L¹` distance `‖flow.ρ t - ρ_t‖₁ ≤ η_l1` and `L^∞` bound `≤ B_tot`!
  have hEndClose {f : ℝ → ℝ} (hfInt : Integrable f volume) (hfB : ∀ x, 0 ≤ f x ∧ f x ≤ B_end)
      (hfMass : (∫ x : ℝ, f x) = M)
      (hMollClose : (∫ x : ℝ, |(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x|) ≤ η_l1 / 2)
      {g : ℝ → ℝ} (hgEq : ∀ x, g x = (1 - σ) * (∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) + σ * M * b_floor x) :
      (∀ x, |g x| ≤ B_tot) ∧ (∫ x : ℝ, |g x - f x|) ≤ η_l1 := by
    obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props ha0
    have hηInt : Integrable (symmMoll1D a ha0) volume :=
      integrable_of_continuous_supp ha0.le hηCD.continuous fun s hs => hηSupp s hs.le
    have hMollBnd (x : ℝ) : 0 ≤ (∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) ∧
        (∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) ≤ B_end := by
      refine ⟨integral_nonneg fun y => mul_nonneg (hηNN _) (hfB y).1, ?_⟩
      have hIn : Integrable (fun y => symmMoll1D a ha0 (x - y) * f y) volume :=
        ((hηInt.comp_sub_left x).mul_const B_end).mono'
          ((hηCD.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hfInt.aestronglyMeasurable)
          (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hηNN _) (hfB y).1)]
            exact mul_le_mul_of_nonneg_left (hfB y).2 (hηNN _))
      calc (∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y)
          ≤ ∫ y : ℝ, symmMoll1D a ha0 (x - y) * B_end :=
            integral_mono hIn ((hηInt.comp_sub_left x).mul_const B_end) fun y => mul_le_mul_of_nonneg_left (hfB y).2 (hηNN _)
        _ = B_end := by rw [integral_mul_const, integral_sub_left_eq_self (symmMoll1D a ha0) volume x, hηInt1, one_mul]
    have hgBnd (x : ℝ) : |g x| ≤ B_tot := by
      rw [hgEq x, abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) (hMollBnd x).1)
        (mul_nonneg (mul_nonneg hσ0.le hM0.le) (hbfNN x)))]
      have h1 : (1 - σ) * (∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) ≤ B_end := by
        calc _ ≤ 1 * B_end := mul_le_mul (by linarith) (hMollBnd x).2 (hMollBnd x).1 zero_le_one
          _ = B_end := one_mul _
      have h2 : σ * M * b_floor x ≤ M * B_bf := by
        calc σ * M * b_floor x = σ * (M * b_floor x) := by ring
          _ ≤ 1 * (M * B_bf) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hbfBnd x) hM0.le)
              (mul_nonneg hM0.le (hbfNN x)) zero_le_one
          _ = M * B_bf := one_mul _
      dsimp only [B_tot]; linarith only [h1, h2]
    have hbfInt : Integrable b_floor volume :=
      integrable_of_continuous_supp (by linarith : 0 ≤ R_base + 3) hbfCD.continuous hbfSupp
    have hMollInt := (moll1D_l1_contraction ha0 hfInt).1
    have hgInt : Integrable g volume := by
      have hEq : g = fun x => (1 - σ) * (∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) + (σ * M) * b_floor x :=
        funext hgEq
      rw [hEq]; exact (hMollInt.const_mul _).add (hbfInt.const_mul _)
    have hPt (x : ℝ) : |g x - f x| ≤
        |(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x| + σ * f x + σ * M * b_floor x := by
      rw [hgEq x]
      have hEq : (1 - σ) * (∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) + σ * M * b_floor x - f x =
          (1 - σ) * ((∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x) + (σ * M * b_floor x - σ * f x) := by ring
      rw [hEq]
      have h1 := abs_add_le ((1 - σ) * ((∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x)) (σ * M * b_floor x - σ * f x)
      have h2 := abs_sub (σ * M * b_floor x) (σ * f x)
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - σ)] at h1
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hσ0.le hM0.le) (hbfNN x)),
        abs_of_nonneg (mul_nonneg hσ0.le (hfB x).1)] at h2
      have h3 : (1 - σ) * |(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x| ≤
          |(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x| := by
        calc _ ≤ 1 * |(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = _ := one_mul _
      linarith only [h1, h2, h3]
    have hDom12 : Integrable (fun x : ℝ => |(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x| + σ * f x) volume :=
      (hMollInt.sub hfInt).abs.add (hfInt.const_mul σ)
    have hL1 : (∫ x : ℝ, |g x - f x|) ≤ η_l1 := by
      calc (∫ x : ℝ, |g x - f x|)
          ≤ ∫ x : ℝ, (|(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x| + σ * f x + σ * M * b_floor x) :=
            integral_mono (hgInt.sub hfInt).abs (hDom12.add (hbfInt.const_mul (σ * M))) hPt
        _ = (∫ x : ℝ, |(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x|) + σ * M + σ * M := by
            have hSubA : Integrable (fun x : ℝ => |(∫ y : ℝ, symmMoll1D a ha0 (x - y) * f y) - f x|) volume :=
              (hMollInt.sub hfInt).abs
            rw [integral_add hDom12 (hbfInt.const_mul (σ * M)), integral_add hSubA (hfInt.const_mul σ),
              integral_const_mul, integral_const_mul, hfMass, hbfInt1, mul_one]
        _ ≤ η_l1 / 2 + η_l1 / 4 + η_l1 / 4 := by
            have hσLe : σ * M ≤ η_l1 / 4 := by
              have h1 : σ ≤ η_l1 / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
              calc σ * M ≤ (η_l1 / (4 * M)) * M := mul_le_mul_of_nonneg_right h1 hM0.le
                _ = η_l1 / 4 := by field_simp [hM0.ne']
            linarith only [hMollClose, hσLe]
        _ = η_l1 := by ring
    exact ⟨hgBnd, hL1⟩
  have hClose0 := hEndClose hρ₀Int hρ₀Bnd hρ₀Mass (ha₀ ha0 ((min_le_right _ _).trans (min_le_left _ _))) hFlow0
  have hClose1 := hEndClose hρ₁Int hρ₁Bnd hρ₁Mass (ha₁ ha0 ((min_le_right _ _).trans (min_le_right _ _))) hFlow1
  have hFlowInt (t : ℝ) : Integrable (flow.ρ t) volume :=
    integrable_of_continuous_supp (by linarith)
      (flow.hρ_smooth.continuous.comp (continuous_const.prodMk continuous_id)) (flow.hρ_supp t)
  refine ⟨flow, density_tallTailApprox_of_l1_le hδ.le (flow.hρ_nonneg 0) (fun x => (hρ₀Bnd x).1) (hFlowInt 0) hρ₀Int
      (hClose0.2.trans (min_le_left _ _)),
    density_tallTailApprox_of_l1_le hδ.le (flow.hρ_nonneg 1) (fun x => (hρ₁Bnd x).1) (hFlowInt 1) hρ₁Int
      (hClose1.2.trans (min_le_left _ _)), ?_⟩
  -- Combine `dysonFlowAction_eq_matytsin` with kinetic, cubic, and log-energy error bounds!
  rw [dysonFlowAction_eq_matytsin flow]
  -- 1. Kinetic excess: `(1 - 4 h)⁻¹ K - K = (4 h / (1 - 4 h)) K ≤ 8 h K ≤ ε / 8`
  have hKinEx : (1 - 4 * h)⁻¹ * K ≤ K + ε / 8 := by
    have hDen : (1 / 2 : ℝ) ≤ 1 - 4 * h := by linarith [hh8]
    have hPos : 0 < 1 - 4 * h := by linarith
    have hDiff : (1 - 4 * h)⁻¹ * K - K = (4 * h / (1 - 4 * h)) * K := by field_simp [hPos.ne']; ring
    have hHle : h ≤ ε / (64 * (K + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hStep : (4 * h / (1 - 4 * h)) * K ≤ 8 * h * K := by
      have h1 : 4 * h / (1 - 4 * h) ≤ 8 * h := by
        rw [div_le_iff₀ hPos]; nlinarith [hDen, hh0]
      exact mul_le_mul_of_nonneg_right h1 hK0
    have hStep2 : 8 * h * K ≤ ε / 8 := by
      have hFrac : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc 8 * h * K ≤ 8 * (ε / (64 * (K + 1))) * K := by
            have := mul_le_mul_of_nonneg_left hHle (by norm_num : (0 : ℝ) ≤ 8)
            exact mul_le_mul_of_nonneg_right this hK0
        _ = (K / (K + 1)) * (ε / 8) := by field_simp [(by linarith : K + 1 ≠ 0)]; ring
        _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right hFrac (by positivity)
        _ = ε / 8 := one_mul _
    linarith only [hDiff, hStep, hStep2]
  -- 2. Cubic excess: `(π² / 6) * (5 h B_end² M + σ M³ I_bf3) ≤ ε / 8 + ε / 8`
  have hCubeEx : (Real.pi ^ 2 / 6) * (5 * h * B_end ^ 2 * M + σ * M ^ 3 * I_bf3) ≤ ε / 8 + ε / 8 := by
    have h1 : (Real.pi ^ 2 / 6) * (5 * h * B_end ^ 2 * M) ≤ ε / 8 := by
      have hHle : h ≤ ε / (8 * (Real.pi ^ 2 * B_end ^ 2 * M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hP1 : (Real.pi ^ 2 / 6) * (5 * h * B_end ^ 2 * M) ≤ h * (Real.pi ^ 2 * B_end ^ 2 * M) := by
        have hNN : 0 ≤ h * (Real.pi ^ 2 * B_end ^ 2 * M) := by positivity
        linarith only [hNN]
      have hFrac : (Real.pi ^ 2 * B_end ^ 2 * M) / (Real.pi ^ 2 * B_end ^ 2 * M + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc (Real.pi ^ 2 / 6) * (5 * h * B_end ^ 2 * M)
          ≤ h * (Real.pi ^ 2 * B_end ^ 2 * M) := hP1
        _ ≤ (ε / (8 * (Real.pi ^ 2 * B_end ^ 2 * M + 1))) * (Real.pi ^ 2 * B_end ^ 2 * M) :=
            mul_le_mul_of_nonneg_right hHle (by positivity)
        _ = ((Real.pi ^ 2 * B_end ^ 2 * M) / (Real.pi ^ 2 * B_end ^ 2 * M + 1)) * (ε / 8) := by
            field_simp [(by positivity : Real.pi ^ 2 * B_end ^ 2 * M + 1 ≠ 0)]
        _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right hFrac (by positivity)
        _ = ε / 8 := one_mul _
    have h2 : (Real.pi ^ 2 / 6) * (σ * M ^ 3 * I_bf3) ≤ ε / 8 := by
      have hσle : σ ≤ ε / (8 * (Real.pi ^ 2 * M ^ 3 * I_bf3 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hP2 : (Real.pi ^ 2 / 6) * (σ * M ^ 3 * I_bf3) ≤ σ * (Real.pi ^ 2 * M ^ 3 * I_bf3) := by
        have hNN : 0 ≤ σ * (Real.pi ^ 2 * M ^ 3 * I_bf3) := by positivity
        linarith only [hNN]
      have hFrac : (Real.pi ^ 2 * M ^ 3 * I_bf3) / (Real.pi ^ 2 * M ^ 3 * I_bf3 + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc (Real.pi ^ 2 / 6) * (σ * M ^ 3 * I_bf3)
          ≤ σ * (Real.pi ^ 2 * M ^ 3 * I_bf3) := hP2
        _ ≤ (ε / (8 * (Real.pi ^ 2 * M ^ 3 * I_bf3 + 1))) * (Real.pi ^ 2 * M ^ 3 * I_bf3) :=
            mul_le_mul_of_nonneg_right hσle (by positivity)
        _ = ((Real.pi ^ 2 * M ^ 3 * I_bf3) / (Real.pi ^ 2 * M ^ 3 * I_bf3 + 1)) * (ε / 8) := by
            field_simp [(by positivity : Real.pi ^ 2 * M ^ 3 * I_bf3 + 1 ≠ 0)]
        _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right hFrac (by positivity)
        _ = ε / 8 := one_mul _
    rw [mul_add]; exact add_le_add h1 h2
  -- 3. Log-energy excess: `|E[flow.ρ 0] - E[ρ₀]| ≤ ε / 8` and `|E[flow.ρ 1] - E[ρ₁]| ≤ ε / 8`!
  have hLog0 : |logEnergy (flow.ρ 0) - logEnergy ρ₀| ≤ C_log * η_l1 := by
    have h1 := logEnergy_sub_abs_le (R := R₀) (B := B_tot) (by dsimp only [R₀]; linarith) hBtotNN
      (flow.hρ_smooth.continuous.comp (continuous_const.prodMk continuous_id)).measurable hρ₀M
      (flow.hρ_supp 0) (fun x hx => hρ₀Supp x (by dsimp only [R₀] at hx; linarith))
      hClose0.1 (fun x => by rw [abs_of_nonneg (hρ₀Bnd x).1]; dsimp only [B_tot]; linarith [(hρ₀Bnd x).2, mul_nonneg hM0.le hBbfNN])
    exact h1.trans (mul_le_mul_of_nonneg_left hClose0.2 hClogNN)
  have hLog1 : |logEnergy (flow.ρ 1) - logEnergy ρ₁| ≤ C_log * η_l1 := by
    have h1 := logEnergy_sub_abs_le (R := R₀) (B := B_tot) (by dsimp only [R₀]; linarith) hBtotNN
      (flow.hρ_smooth.continuous.comp (continuous_const.prodMk continuous_id)).measurable hρ₁M
      (flow.hρ_supp 1) (fun x hx => hρ₁Supp x (by dsimp only [R₀] at hx; linarith))
      hClose1.1 (fun x => by rw [abs_of_nonneg (hρ₁Bnd x).1]; dsimp only [B_tot]; linarith [(hρ₁Bnd x).2, mul_nonneg hM0.le hBbfNN])
    exact h1.trans (mul_le_mul_of_nonneg_left hClose1.2 hClogNN)
  have hLogSmall : C_log * η_l1 ≤ ε / 8 := by
    have h1 : η_l1 ≤ ε / (8 * (C_log + 1)) := min_le_right _ _
    have hFrac : C_log / (C_log + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C_log * η_l1 ≤ C_log * (ε / (8 * (C_log + 1))) := mul_le_mul_of_nonneg_left h1 hClogNN
      _ = (C_log / (C_log + 1)) * (ε / 8) := by field_simp [(by linarith : C_log + 1 ≠ 0)]
      _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right hFrac (by positivity)
      _ = ε / 8 := one_mul _
  have hCubeScaled := mul_le_mul_of_nonneg_left hCube (show 0 ≤ Real.pi ^ 2 / 6 by positivity)
  linarith only [hKin, hKinEx, hCubeScaled, hCubeEx, (abs_le.mp hLog0).1, (abs_le.mp hLog1).2, hLogSmall, hε]

end

end AggarwalHuang
