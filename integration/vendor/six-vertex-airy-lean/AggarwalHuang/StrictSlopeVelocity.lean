import AHMeasureCompat
import AggarwalHuang.TallBridgeHydrodynamicLimit
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Variational Optimality, Riesz Velocity, and Weak Time-Derivative of the Inverse Height

This module implements Steps 0, 1, and 2 of the strict-slope Euler–Lagrange PDE pipeline:
1. **Step 0 (`isTallFixedBridgeLimit_upgrade_regular`, `strictSlope_variational_optimality`)**:
   Upgrades any fixed-boundary hydrodynamic limit `IsTallFixedBridgeLimit` with `L^(3/2) = m ≥ 1`
   to `TallBridgeRegularLimit` + `TallSubseqConverges`, and extracts finite kinetic action `K_ν`
   and the competitor variational inequality.
2. **Step 1 (`exists_velocity_of_benamouBrenier_bound`)**:
   Applies Hahn–Banach (`exists_extension_norm_eq`) and Hilbert-space Riesz representation
   (`InnerProductSpace.toDual`) on `Lp ℝ 2 μ_ρ` to construct a Borel-measurable velocity
   `u_m : ℝ × ℝ → ℝ` representing the linear part of `benamouBrenierDual ν` with
   `(1 / 2) * ∫ u_m² dμ_ρ ≤ K_ν`.
3. **Step 2 (`invertedHeight_tail_iff_and_map`, `measurePreserving_invertedHeight`,
   `weak_dt_tail_of_velocity`, `weak_dt_invertedHeight_of_velocity`)**:
   Establishes the exact pushforward identity `ν_t = (G_inv t)_* Leb|_{(0, M)}`,
   `MeasurePreserving (fun p => (p.1, G_inv p))`, the weak continuity equation `∂_t T = u_m ρ`,
   and via 1D time-mollification + smooth FTC, the weak time-derivative `∂_t G_inv = v` in rank
   coordinates, where `v(t, y) := u_m(t, G_inv(t, y))`.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology Interval RealInnerProductSpace

noncomputable section

/-! ### Step 0: Regular Limit Upgrade & Strict-Slope Variational Optimality -/

/-- When `L ^ (3 / 2 : ℝ) = (m : ℝ)` for `m ≥ 1`, any `IsTallFixedBridgeLimit L G H ν`
upgrades to a `TallBridgeRegularLimit L G H ν` together with a strictly increasing sequence
`kSeq` along which `TallSubseqConverges L G H kSeq ν` holds with exact aspect ratios. -/
theorem isTallFixedBridgeLimit_upgrade_regular {L U : ℝ} {m : ℕ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H)
    (hLim : IsTallFixedBridgeLimit L G H ν) :
    TallBridgeRegularLimit L G H ν ∧
    ∃ kSeq : ℕ → ℕ, StrictMono kSeq ∧
      (∀ j, ∃ n, kSeq j ≤ n ∧ (n : ℝ) = L ^ (3 / 2 : ℝ) * (kSeq j : ℝ)) ∧
      TallSubseqConverges L G H kSeq ν := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  let kBase : ℕ → ℕ := fun j => j + 1
  have hkBaseStrict : StrictMono kBase := fun _ _ h => Nat.succ_lt_succ h
  have hkBaseGood (j : ℕ) : ∃ n : ℕ, kBase j ≤ n ∧ (n : ℝ) = M * (kBase j : ℝ) := by
    refine ⟨m * kBase j, Nat.le_mul_of_pos_left _ hm, ?_⟩
    push_cast; rw [show M = (m : ℝ) from hLm]
  obtain ⟨φ, ν', hφMono, hReg', hConv'⟩ :=
    exists_tallBridge_subsequential_limit hL hU hG hH kBase hkBaseStrict hkBaseGood
  let kSeq : ℕ → ℕ := kBase ∘ φ
  have hkSeqStrict : StrictMono kSeq := hkBaseStrict.comp hφMono
  have hkSeqExact (j : ℕ) : ∃ n : ℕ, kSeq j ≤ n ∧ (n : ℝ) = M * (kSeq j : ℝ) := hkBaseGood (φ j)
  -- Identify `ν' = ν` via `measure_eq_of_tallTailApprox`
  have hEqν : ν' = ν := by
    funext t
    refine measure_eq_of_tallTailApprox (by rw [hReg'.total]; exact ENNReal.ofReal_ne_top)
      (by rw [hLim.total]; exact ENNReal.ofReal_ne_top) fun ε hε => ?_
    have hkAtTop : Tendsto kSeq atTop atTop := hkSeqStrict.tendsto_atTop
    have hEv1 := hConv' (ε / 2) (half_pos hε) (1 / 4) (by norm_num)
    have hEv2 := hkAtTop.eventually (hLim.converges (ε / 2) (half_pos hε) (1 / 4) (by norm_num))
    have hEvPos := hkAtTop.eventually (eventually_gt_atTop (0 : ℕ))
    obtain ⟨j, hkPos, h1, h2⟩ := (hEvPos.and (hEv1.and hEv2)).exists
    let k : ℕ := kSeq j
    obtain ⟨n, hkn, hRatio⟩ := hkSeqExact j
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
    have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkR.ne').mpr hRatio
    have hS_pos : 0 < tallBridgeHeightScale k := tallBridgeHeightScale_pos hkPos
    obtain ⟨E₁, _, hE₁Pr, hE₁Good⟩ := h1 n hkn hRatio
    obtain ⟨E₂, _, hE₂Pr, hE₂Good⟩ := h2 n hkn hRatio
    let a := tallFixedBridgeEndpoint G k n
    let b := tallFixedBridgeEndpoint H k n
    have haStrict : StrictAnti a := fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hG.2.1 hij) hS_pos
    have hbStrict : StrictAnti b := fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hH.2.1 hij) hS_pos
    haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure a b) :=
      freeOrderedBridgeMeasure_isProbability haStrict hbStrict
    have hInterPr : (freeOrderedBridgeMeasure a b).real (E₁ ∩ E₂)ᶜ ≤ 1 / 2 := by
      rw [compl_inter]
      exact (measureReal_union_le _ _).trans (by linarith only [hE₁Pr, hE₂Pr])
    have hNonempty : (E₁ ∩ E₂).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hInterPr
      norm_num at hInterPr
    obtain ⟨p, hp1, hp2⟩ := hNonempty
    have hTr := ((hE₁Good p hp1).2 t).swap.trans ((hE₂Good p hp2).2 t)
    rwa [show ε / 2 + ε / 2 = ε by ring] at hTr
  subst hEqν
  exact ⟨hReg', kSeq, hkSeqStrict, hkSeqExact, hConv'⟩

/-- **Strict-Slope Variational Optimality**:
For strict-slope endpoints `(G_δ, H_δ)` with `L ^ (3 / 2 : ℝ) = (m : ℝ)` (`1 ≤ m`),
the unique hydrodynamic limit `ν` satisfies `TallBridgeRegularLimit`, has cubic-integrable
density `ρ := regularLimitDensity ν`, finite Benamou–Brenier kinetic action `K_ν ≥ 0`,
and minimizes `K + (π² / 6) ∫₀¹ ∫ ρ³` over all regular competitors matching the endpoints. -/
theorem strictSlope_variational_optimality {L U δ : ℝ} {m : ℕ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H)
    (hLim : IsTallFixedBridgeLimit L (strictSlopeProfile δ G) (strictSlopeProfile δ H) ν) :
    TallBridgeRegularLimit L (strictSlopeProfile δ G) (strictSlopeProfile δ H) ν ∧
    Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
    ∃ K_ν ≥ (0 : ℝ),
      (∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν ψ ≤ K_ν) ∧
      (∀ (ν_comp : UnitTime → Measure ℝ) (K_comp : ℝ),
        TallBridgeRegularLimit L (strictSlopeProfile δ G) (strictSlopeProfile δ H) ν_comp →
        Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν_comp p.1 p.2) ^ 3)
          (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) →
        (∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν_comp ψ ≤ K_comp) →
        K_ν + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν t x) ^ 3) ≤
          K_comp + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_comp t x) ^ 3)) := by
  let U' : ℝ := U + 2 * δ * L ^ (1 / 2 : ℝ)
  let R_end : ℝ := U' * L + U' + 1
  have hU'0 : 0 ≤ U' := by dsimp only [U']; positivity
  have hRend0 : 0 ≤ R_end := by dsimp only [R_end]; positivity
  have hGδ := tallRectangleEndpointProfile_strictSlope hL hU hδ hG
  have hHδ := tallRectangleEndpointProfile_strictSlope hL hU hδ hH
  obtain ⟨hReg, kSeq, hkMono, hkExact, hSubConv⟩ :=
    isTallFixedBridgeLimit_upgrade_regular hL hU'0 hm hLm hGδ hHδ hLim
  obtain ⟨ρ₀, hρ₀M, hρ₀Int, hρ₀WD, hρ₀Bnd, hρ₀Supp⟩ := cleanStrictSlopeDensity hL hU hδ hG
  obtain ⟨ρ₁, hρ₁M, hρ₁Int, hρ₁WD, hρ₁Bnd, hρ₁Supp⟩ := cleanStrictSlopeDensity hL hU hδ hH
  obtain ⟨μ_geo, hGeoReg, hGeoCube, hGeoBB⟩ := geodesicProfile_regularLimit_and_action hL hU hδ hG hH
  have hUpGeo := strictSlope_upper_from_competitor hL hU hδ hG hH hρ₀M hρ₁M hρ₀Int hρ₁Int
    hρ₀WD hρ₁WD hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hkMono hkExact hGeoReg hGeoCube hGeoBB hReg hSubConv
  obtain ⟨hCube, hBBGeo⟩ := matytsinDual_lower_bound hL hReg (by positivity : 0 ≤ 1 / δ) hRend0
    hρ₀M hρ₁M (by rw [hReg.start]; exact hρ₀WD) (by rw [hReg.finish]; exact hρ₁WD)
    hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hUpGeo
  let S : Set ℝ := {r | ∃ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ ∧ benamouBrenierDual ν ψ = r}
  have hZeroTest : SmoothCompactTest (fun _ _ => (0 : ℝ)) :=
    smoothCompactTest_of_contDiffTop zero_lt_one contDiff_const fun _ _ _ => rfl
  have hZeroVal : benamouBrenierDual ν (fun _ _ => (0 : ℝ)) = 0 := by
    unfold benamouBrenierDual
    simp [deriv_const]
  have hSNe : S.Nonempty := ⟨0, fun _ _ => 0, hZeroTest, hZeroVal⟩
  have hSBdd : BddAbove S := by
    refine ⟨2 * L ^ (3 / 2 : ℝ) * R_end ^ 2 +
      (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity μ_geo t x) ^ 3) -
      (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν t x) ^ 3), ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    have h1 := hBBGeo ψ hψ
    linarith only [h1]
  let K_ν : ℝ := sSup S
  have hKν0 : 0 ≤ K_ν := le_csSup hSBdd ⟨fun _ _ => 0, hZeroTest, hZeroVal⟩
  have hBB : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν ψ ≤ K_ν :=
    fun ψ hψ => le_csSup hSBdd ⟨ψ, hψ, rfl⟩
  refine ⟨hReg, hCube, K_ν, hKν0, hBB, fun ν_comp K_comp hRegC hCubeC hBBC => ?_⟩
  have hUpC := strictSlope_upper_from_competitor hL hU hδ hG hH hρ₀M hρ₁M hρ₀Int hρ₁Int
    hρ₀WD hρ₁WD hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hkMono hkExact hRegC hCubeC hBBC hReg hSubConv
  have hBBLo := (matytsinDual_lower_bound hL hReg (by positivity : 0 ≤ 1 / δ) hRend0
    hρ₀M hρ₁M (by rw [hReg.start]; exact hρ₀WD) (by rw [hReg.finish]; exact hρ₁WD)
    hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hUpC).2
  have hSupLe : K_ν ≤ K_comp +
      (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_comp t x) ^ 3) -
      (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν t x) ^ 3) := by
    refine csSup_le hSNe ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have h1 := hBBLo ψ hψ
    linarith only [h1]
  linarith only [hSupLe]

/-! ### Step 1: Weighted Space-Time Measure `μ_ρ` and Riesz Velocity `u_m` -/

/-- The finite space-time measure `dμ_ρ(t, x) = ρ(t, x) dt dx` on `(0, 1) × ℝ`. -/
def regularLimitWeightedMeasure (ν : UnitTime → Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))).withDensity
    (fun p => ENNReal.ofReal (regularLimitDensity ν p.1 p.2))

/-- Total mass of `regularLimitWeightedMeasure ν` equals `L ^ (3 / 2 : ℝ)`. -/
theorem regularLimitWeightedMeasure_total {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν) :
    regularLimitWeightedMeasure ν univ = ENNReal.ofReal (L ^ (3 / 2 : ℝ)) := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hρMeas, _, _, _, hρWD⟩ := regularLimitDensity_props hL hReg
  have hρMeas' : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (regularLimitDensity ν p.1 p.2)) :=
    hρMeas.ennreal_ofReal
  unfold regularLimitWeightedMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hρMeas'.aemeasurable]
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ x : ℝ, ENNReal.ofReal (regularLimitDensity ν t x)) = ENNReal.ofReal M := by
    have h1 := hReg.total (clampUnitTime t)
    rw [(hρWD t ht).2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  rw [setLIntegral_congr_fun measurableSet_Ioo hSlice, setLIntegral_const,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Iterated integral formula for bounded jointly continuous functions against `μ_ρ`. -/
theorem integral_regularLimitWeightedMeasure {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {F : ℝ → ℝ → ℝ} (hFC : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F) (regularLimitWeightedMeasure ν) ∧
    (∫ p : ℝ × ℝ, F p.1 p.2 ∂regularLimitWeightedMeasure ν) =
      ∫ t in (0 : ℝ)..1, ∫ x : ℝ, F t x ∂ν (clampUnitTime t) := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  obtain ⟨hρMeas, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, _, hρWD⟩ := regularLimitDensity_props hL hReg
  let μ_ρ := regularLimitWeightedMeasure ν
  haveI : IsFiniteMeasure μ_ρ := ⟨by rw [regularLimitWeightedMeasure_total hL hReg]; exact ENNReal.ofReal_lt_top⟩
  let R : ℝ := max R_s R_ρ
  have hRPos : 0 < R := lt_of_lt_of_le hRsPos (le_max_left _ _)
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFC.continuousOn (s := K)
  have hMemK : ∀ᵐ p ∂μ_ρ, p ∈ K := by
    rw [ae_iff]
    change μ_ρ Kᶜ = 0
    unfold μ_ρ regularLimitWeightedMeasure K
    rw [withDensity_apply _ (isClosed_Icc.prod isClosed_Icc).measurableSet.compl,
      Measure.restrict_restrict (isClosed_Icc.prod isClosed_Icc).measurableSet.compl]
    refine setLIntegral_eq_zero ((isClosed_Icc.prod isClosed_Icc).measurableSet.compl.inter
      (measurableSet_Ioo.prod MeasurableSet.univ)) fun ⟨t, x⟩ hp => ?_
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := hp.2.1
    have hNot : ¬ (t ∈ Icc (0 : ℝ) 1 ∧ x ∈ Icc (-R) R) := hp.1
    have hxOut : R_ρ < |x| := by
      have hxNot : x ∉ Icc (-R) R := fun hxIn => hNot ⟨Ioo_subset_Icc_self htIoo, hxIn⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at hxNot
      have hLe : R_ρ ≤ R := le_max_right _ _
      rw [lt_abs]
      rcases hxNot with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    rw [hρSupp t x (Or.inr hxOut), ENNReal.ofReal_zero]; rfl
  have hInt : Integrable (Function.uncurry F) μ_ρ := by
    refine (integrable_const (max B 0)).mono' hFC.aestronglyMeasurable ?_
    filter_upwards [hMemK] with p hp
    exact (hB p hp).trans (le_max_left _ 0)
  refine ⟨hInt, ?_⟩
  have hρMeas' : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (regularLimitDensity ν p.1 p.2)) :=
    hρMeas.ennreal_ofReal
  have hIntWD : Integrable (fun p : ℝ × ℝ => regularLimitDensity ν p.1 p.2 * F p.1 p.2)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    have h1 := (integrable_withDensity_iff hρMeas'
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hInt
    refine h1.congr (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρNN p.1 p.2), mul_comm]; rfl
  have hIntProd : Integrable (fun p : ℝ × ℝ => regularLimitDensity ν p.1 p.2 * F p.1 p.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hIntWD
  change (∫ p : ℝ × ℝ, Function.uncurry F p ∂μ_ρ) = _
  rw [show μ_ρ = (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))).withDensity
      (fun p => ENNReal.ofReal (regularLimitDensity ν p.1 p.2)) from rfl,
    integral_withDensity_eq_integral_toReal_smul hρMeas' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hEqSmul : (fun p : ℝ × ℝ => (ENNReal.ofReal (regularLimitDensity ν p.1 p.2)).toReal • Function.uncurry F p) =
      fun p => regularLimitDensity ν p.1 p.2 * F p.1 p.2 := funext fun p => by
    simp only [ENNReal.toReal_ofReal (hρNN p.1 p.2), smul_eq_mul, Function.uncurry]
  rw [hEqSmul, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ hIntProd, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hρtM : Measurable (regularLimitDensity ν t) := hρMeas.comp (measurable_const.prodMk measurable_id)
  rw [(hρWD t ht).2, integral_withDensity_eq_integral_toReal_smul hρtM.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hρNN t x), smul_eq_mul]

set_option maxHeartbeats 600000 in
/-- **Step 1 (Hahn–Banach + Hilbert-Space Riesz Velocity)**:
Given `TallBridgeRegularLimit L G H ν` and a finite Benamou–Brenier dual bound
`∀ ψ, SmoothCompactTest ψ → benamouBrenierDual ν ψ ≤ K_ν`, there exists a Borel-measurable
velocity field `u_m : ℝ × ℝ → ℝ` in `L²(μ_ρ)` with `(1 / 2) ∫ u_m² dμ_ρ ≤ K_ν` representing
the linear part of `benamouBrenierDual ν`. -/
theorem exists_velocity_of_benamouBrenier_bound {L K_ν : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν) (hKν : 0 ≤ K_ν)
    (hBB : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν ψ ≤ K_ν) :
    let μ_ρ := regularLimitWeightedMeasure ν
    ∃ u_m : ℝ × ℝ → ℝ, Measurable u_m ∧ MemLp u_m 2 μ_ρ ∧
      (1 / 2 : ℝ) * (∫ p : ℝ × ℝ, (u_m p) ^ 2 ∂μ_ρ) ≤ K_ν ∧
      ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ →
        (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
        (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) =
          ∫ p : ℝ × ℝ, u_m p * deriv (ψ p.1) p.2 ∂μ_ρ := by
  intro μ_ρ
  haveI : IsFiniteMeasure μ_ρ := ⟨by rw [regularLimitWeightedMeasure_total hL hReg]; exact ENNReal.ofReal_lt_top⟩
  have hFinT (t : UnitTime) : IsFiniteMeasure (ν t) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
  let L_ν (ψ : ℝ → ℝ → ℝ) : ℝ :=
    (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
    (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t))
  let Q_ν (ψ : ℝ → ℝ → ℝ) : ℝ :=
    ∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t)
  have hIntCont {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (t : UnitTime) :
      Integrable (F (t : ℝ)) (ν t) := by
    haveI := hFinT t
    obtain ⟨R_s, _, hSupp⟩ := hReg.compactSupport
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
    refine (integrable_const (max B 0)).mono' (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    have hMem : ∀ᵐ x ∂ν t, x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp t
    filter_upwards [hMem] with x hx
    exact (hB x hx).trans (le_max_left _ 0)
  have hMemLpDeriv {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      MemLp (fun p : ℝ × ℝ => deriv (ψ p.1) p.2) 2 μ_ρ := by
    obtain ⟨B, hB0, hB⟩ := hψ.uniform_bounds
    have hMemT : ∀ᵐ p ∂μ_ρ, p.1 ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      change μ_ρ (Prod.fst ⁻¹' Icc (0 : ℝ) 1)ᶜ = 0
      unfold μ_ρ regularLimitWeightedMeasure
      rw [withDensity_apply _ (measurable_fst measurableSet_Icc).compl,
        Measure.restrict_restrict (measurable_fst measurableSet_Icc).compl]
      refine setLIntegral_eq_zero ((measurable_fst measurableSet_Icc).compl.inter
        (measurableSet_Ioo.prod MeasurableSet.univ)) fun p hp => ?_
      exact absurd (Ioo_subset_Icc_self hp.2.1) hp.1
    refine MemLp.of_bound hψ.hCont1.aestronglyMeasurable B ?_
    filter_upwards [hMemT] with p hp
    rw [Real.norm_eq_abs]; exact (hB p.1 hp p.2).2.1
  have hQEqNormSq {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      Q_ν ψ = ‖(hMemLpDeriv hψ).toLp (fun p : ℝ × ℝ => deriv (ψ p.1) p.2)‖ ^ 2 := by
    have hSqCont : Continuous (Function.uncurry (fun t x => (deriv (ψ t) x) ^ 2)) := by
      simpa only [Function.uncurry, Pi.pow_def] using! hψ.hCont1.pow 2
    have h1 := (integral_regularLimitWeightedMeasure hL hReg hSqCont).2
    have h2 : ‖(hMemLpDeriv hψ).toLp (fun p : ℝ × ℝ => deriv (ψ p.1) p.2)‖ ^ 2 =
        ∫ p : ℝ × ℝ, (deriv (ψ p.1) p.2) ^ 2 ∂μ_ρ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hMemLpDeriv hψ).coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial, sq]
    rw [h2]; exact h1.symm
  have hLSmul (c : ℝ) {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      L_ν (fun t x => c * ψ t x) = c * L_ν ψ := by
    dsimp only [L_ν]
    have hdT (t x : ℝ) : deriv (fun s => c * ψ s x) t = c * deriv (fun s => ψ s x) t :=
      deriv_const_mul c ((hψ.hTimeCD x).differentiable (by norm_num) t)
    simp_rw [hdT, integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hLAdd {ψ₁ ψ₂ : ℝ → ℝ → ℝ} (hψ₁ : SmoothCompactTest ψ₁) (hψ₂ : SmoothCompactTest ψ₂) :
      L_ν (fun t x => ψ₁ t x + ψ₂ t x) = L_ν ψ₁ + L_ν ψ₂ := by
    dsimp only [L_ν]
    have hdT (t x : ℝ) : deriv (fun s => ψ₁ s x + ψ₂ s x) t =
        deriv (fun s => ψ₁ s x) t + deriv (fun s => ψ₂ s x) t :=
      deriv_add ((hψ₁.hTimeCD x).differentiable (by norm_num) t) ((hψ₂.hTimeCD x).differentiable (by norm_num) t)
    simp_rw [hdT]
    have hI1 := integral_add (hIntCont hψ₁.hCont0 unitTimeOne) (hIntCont hψ₂.hCont0 unitTimeOne)
    have hI0 := integral_add (hIntCont hψ₁.hCont0 unitTimeZero) (hIntCont hψ₂.hCont0 unitTimeZero)
    have hIt (t : ℝ) : (∫ x, (deriv (fun s => ψ₁ s x) t + deriv (fun s => ψ₂ s x) t) ∂ν (clampUnitTime t)) =
        (∫ x, deriv (fun s => ψ₁ s x) t ∂ν (clampUnitTime t)) +
        (∫ x, deriv (fun s => ψ₂ s x) t ∂ν (clampUnitTime t)) := by
      haveI := hFinT (clampUnitTime t)
      obtain ⟨B₁, _, hB₁⟩ := hψ₁.uniform_bounds
      obtain ⟨B₂, _, hB₂⟩ := hψ₂.uniform_bounds
      have hIntT {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
          Integrable (fun x => deriv (fun s => ψ s x) t) (ν (clampUnitTime t)) := by
        obtain ⟨R_s, _, hSupp⟩ := hReg.compactSupport
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hψ.hContT.comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
        refine (integrable_const (max B 0)).mono'
          (hψ.hContT.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
        have hMem : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
        filter_upwards [hMem] with x hx; exact (hB x hx).trans (le_max_left _ 0)
      exact integral_add (hIntT hψ₁) (hIntT hψ₂)
    simp_rw [hIt]
    have hC1 := (continuous_integral_of_regularLimit hL hReg hψ₁.hContT).intervalIntegrable (μ := volume) 0 1
    have hC2 := (continuous_integral_of_regularLimit hL hReg hψ₂.hContT).intervalIntegrable (μ := volume) 0 1
    rw [intervalIntegral.integral_add hC1 hC2]
    change _ = _
    rw [show (∫ x, (ψ₁ 1 x + ψ₂ 1 x) ∂ν unitTimeOne) = (∫ x, ψ₁ 1 x ∂ν unitTimeOne) + (∫ x, ψ₂ 1 x ∂ν unitTimeOne) from hI1,
        show (∫ x, (ψ₁ 0 x + ψ₂ 0 x) ∂ν unitTimeZero) = (∫ x, ψ₁ 0 x ∂ν unitTimeZero) + (∫ x, ψ₂ 0 x ∂ν unitTimeZero) from hI0]
    ring
  have hQSmul (c : ℝ) {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      Q_ν (fun t x => c * ψ t x) = c ^ 2 * Q_ν ψ := by
    dsimp only [Q_ν]
    have hd1 (t x : ℝ) : (deriv (fun y => c * ψ t y) x) ^ 2 = c ^ 2 * (deriv (ψ t) x) ^ 2 := by
      rw [deriv_const_mul c ((hψ.hSpaceCD t).differentiable (by norm_num) x)]; ring
    simp_rw [hd1, integral_const_mul, intervalIntegral.integral_const_mul]
  -- Quadratic discriminant bound: `|L_ν ψ| ≤ √(2 K_ν) * ‖toLp (deriv ψ)‖`
  have hBoundL {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      |L_ν ψ| ≤ Real.sqrt (2 * K_ν) * ‖(hMemLpDeriv hψ).toLp (fun p : ℝ × ℝ => deriv (ψ p.1) p.2)‖ := by
    have hQuad (c : ℝ) : c * L_ν ψ - (1 / 2 : ℝ) * c ^ 2 * Q_ν ψ ≤ K_ν := by
      have h1 := hBB (fun t x => c * ψ t x) (hψ.smul c)
      change L_ν (fun t x => c * ψ t x) - (1 / 2 : ℝ) * Q_ν (fun t x => c * ψ t x) ≤ K_ν at h1
      rw [hLSmul c hψ, hQSmul c hψ] at h1
      linarith only [h1]
    have hQNN : 0 ≤ Q_ν ψ := by rw [hQEqNormSq hψ]; positivity
    have hSqLe : (L_ν ψ) ^ 2 ≤ (2 * K_ν) * Q_ν ψ := by
      rcases hQNN.eq_or_lt with hQ0 | hQPos
      · rw [← hQ0, mul_zero]
        have hL0 : L_ν ψ = 0 := by
          by_contra hNe
          have h1 := hQuad ((K_ν + 1) / L_ν ψ)
          rw [← hQ0, mul_zero, sub_zero, div_mul_cancel₀ _ hNe] at h1
          linarith only [h1]
        rw [hL0]; norm_num
      · have h1 := hQuad (L_ν ψ / Q_ν ψ)
        have hEq : (L_ν ψ / Q_ν ψ) * L_ν ψ - (1 / 2 : ℝ) * (L_ν ψ / Q_ν ψ) ^ 2 * Q_ν ψ =
            (L_ν ψ) ^ 2 / (2 * Q_ν ψ) := by field_simp [hQPos.ne']; ring
        rw [hEq, div_le_iff₀ (by positivity)] at h1
        linarith only [h1]
    rw [hQEqNormSq hψ] at hSqLe
    have hSqrt := Real.sqrt_le_sqrt hSqLe
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at hSqrt
    exact hSqrt
  -- Build the subspace `W ⊆ Lp ℝ 2 μ_ρ` of spatial derivatives of `SmoothCompactTest` functions
  let dToLp (ψ : ℝ → ℝ → ℝ) (hψ : SmoothCompactTest ψ) : Lp ℝ 2 μ_ρ :=
    (hMemLpDeriv hψ).toLp (fun p : ℝ × ℝ => deriv (ψ p.1) p.2)
  have hdToLp_zero : dToLp (fun _ _ => 0)
      (smoothCompactTest_of_contDiffTop zero_lt_one contDiff_const fun _ _ _ => rfl) = 0 := by
    apply Lp.ext
    filter_upwards [(hMemLpDeriv (smoothCompactTest_of_contDiffTop zero_lt_one contDiff_const fun _ _ _ => rfl)).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 μ_ρ] with p hp1 hp2
    dsimp only [dToLp]
    rw [hp1, hp2, deriv_const]; rfl
  have hdToLp_add {ψ₁ ψ₂ : ℝ → ℝ → ℝ} (hψ₁ : SmoothCompactTest ψ₁) (hψ₂ : SmoothCompactTest ψ₂) :
      dToLp (fun t x => ψ₁ t x + ψ₂ t x) (hψ₁.add hψ₂) = dToLp ψ₁ hψ₁ + dToLp ψ₂ hψ₂ := by
    apply Lp.ext
    filter_upwards [(hMemLpDeriv (hψ₁.add hψ₂)).coeFn_toLp, Lp.coeFn_add (dToLp ψ₁ hψ₁) (dToLp ψ₂ hψ₂),
      (hMemLpDeriv hψ₁).coeFn_toLp, (hMemLpDeriv hψ₂).coeFn_toLp] with p hp hpA hp1 hp2
    rw [hp, hpA, Pi.add_apply, hp1, hp2]
    exact deriv_add ((hψ₁.hSpaceCD p.1).differentiable (by norm_num) p.2)
      ((hψ₂.hSpaceCD p.1).differentiable (by norm_num) p.2)
  have hdToLp_smul (c : ℝ) {ψ : ℝ → ℝ → ℝ} (hψ : SmoothCompactTest ψ) :
      dToLp (fun t x => c * ψ t x) (hψ.smul c) = c • dToLp ψ hψ := by
    apply Lp.ext
    filter_upwards [(hMemLpDeriv (hψ.smul c)).coeFn_toLp, Lp.coeFn_smul c (dToLp ψ hψ),
      (hMemLpDeriv hψ).coeFn_toLp] with p hp hpS hp1
    rw [hp, hpS, Pi.smul_apply, smul_eq_mul, hp1]
    exact deriv_const_mul c ((hψ.hSpaceCD p.1).differentiable (by norm_num) p.2)
  let W : Subspace ℝ (Lp ℝ 2 μ_ρ) :=
    { carrier := {f : Lp ℝ 2 μ_ρ | ∃ ψ : ℝ → ℝ → ℝ, ∃ hψ : SmoothCompactTest ψ, f = dToLp ψ hψ}
      zero_mem' := ⟨fun _ _ => 0, smoothCompactTest_of_contDiffTop zero_lt_one contDiff_const fun _ _ _ => rfl,
        hdToLp_zero.symm⟩
      add_mem' := by
        rintro _ _ ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, rfl⟩
        exact ⟨fun t x => ψ₁ t x + ψ₂ t x, hψ₁.add hψ₂, (hdToLp_add hψ₁ hψ₂).symm⟩
      smul_mem' := by
        rintro c _ ⟨ψ, hψ, rfl⟩
        exact ⟨fun t x => c * ψ t x, hψ.smul c, (hdToLp_smul c hψ).symm⟩ }
  -- Well-definedness of `L_ν` on `W`
  have hLWellDef {ψ₁ ψ₂ : ℝ → ℝ → ℝ} (hψ₁ : SmoothCompactTest ψ₁) (hψ₂ : SmoothCompactTest ψ₂)
      (hEq : dToLp ψ₁ hψ₁ = dToLp ψ₂ hψ₂) : L_ν ψ₁ = L_ν ψ₂ := by
    have hDiff0 : dToLp (fun t x => ψ₁ t x - ψ₂ t x) (hψ₁.sub hψ₂) = 0 := by
      have hFun : (fun t x => ψ₁ t x - ψ₂ t x) = fun t x => ψ₁ t x + (-1 : ℝ) * ψ₂ t x := funext fun t => funext fun x => by ring
      have h1 : dToLp (fun t x => ψ₁ t x - ψ₂ t x) (hψ₁.sub hψ₂) =
          dToLp (fun t x => ψ₁ t x + (-1 : ℝ) * ψ₂ t x) (hψ₁.add (hψ₂.smul (-1))) := by
        apply Lp.ext
        filter_upwards [(hMemLpDeriv (hψ₁.sub hψ₂)).coeFn_toLp,
          (hMemLpDeriv (hψ₁.add (hψ₂.smul (-1)))).coeFn_toLp] with p hp1 hp2
        rw [hp1, hp2]; congr 1; funext x; ring
      rw [h1, hdToLp_add hψ₁ (hψ₂.smul (-1)), hdToLp_smul (-1) hψ₂, hEq, neg_one_smul, add_neg_cancel]
    have hB := hBoundL (hψ₁.sub hψ₂)
    change |L_ν (fun t x => ψ₁ t x - ψ₂ t x)| ≤ Real.sqrt (2 * K_ν) * ‖dToLp (fun t x => ψ₁ t x - ψ₂ t x) (hψ₁.sub hψ₂)‖ at hB
    rw [hDiff0, norm_zero, mul_zero] at hB
    have h0 : L_ν (fun t x => ψ₁ t x - ψ₂ t x) = 0 := abs_nonpos_iff.mp hB
    have hSub : L_ν (fun t x => ψ₁ t x - ψ₂ t x) = L_ν ψ₁ - L_ν ψ₂ := by
      have hFun : (fun t x => ψ₁ t x - ψ₂ t x) = fun t x => ψ₁ t x + (-1 : ℝ) * ψ₂ t x := funext fun t => funext fun x => by ring
      rw [hFun, hLAdd hψ₁ (hψ₂.smul (-1)), hLSmul (-1) hψ₂]; ring
    linarith only [h0, hSub]
  let L_W_lin : W →ₗ[ℝ] ℝ :=
    { toFun := fun f => L_ν (Classical.choose f.property)
      map_add' := fun f g => by
        obtain ⟨hψf, hEqf⟩ := Classical.choose_spec f.property
        obtain ⟨hψg, hEqg⟩ := Classical.choose_spec g.property
        obtain ⟨hψfg, hEqfg⟩ := Classical.choose_spec (f + g).property
        have hEq1 : dToLp (Classical.choose (f + g).property) hψfg =
            dToLp (fun t x => Classical.choose f.property t x + Classical.choose g.property t x) (hψf.add hψg) := by
          rw [hdToLp_add hψf hψg, ← hEqf, ← hEqg, ← hEqfg]; rfl
        rw [hLWellDef hψfg (hψf.add hψg) hEq1, hLAdd hψf hψg]
      map_smul' := fun c f => by
        obtain ⟨hψf, hEqf⟩ := Classical.choose_spec f.property
        obtain ⟨hψcf, hEqcf⟩ := Classical.choose_spec (c • f).property
        have hEq1 : dToLp (Classical.choose (c • f).property) hψcf =
            dToLp (fun t x => c * Classical.choose f.property t x) (hψf.smul c) := by
          rw [hdToLp_smul c hψf, ← hEqf, ← hEqcf]; rfl
        rw [RingHom.id_apply, smul_eq_mul, hLWellDef hψcf (hψf.smul c) hEq1, hLSmul c hψf] }
  let L_W : StrongDual ℝ W :=
    L_W_lin.mkContinuous (Real.sqrt (2 * K_ν)) fun f => by
      obtain ⟨hψf, hEqf⟩ := Classical.choose_spec f.property
      rw [Real.norm_eq_abs]
      calc |L_ν (Classical.choose f.property)|
          ≤ Real.sqrt (2 * K_ν) * ‖dToLp (Classical.choose f.property) hψf‖ := hBoundL hψf
        _ = Real.sqrt (2 * K_ν) * ‖(f : Lp ℝ 2 μ_ρ)‖ := by rw [← hEqf]
  have hLW_norm : ‖L_W‖ ≤ Real.sqrt (2 * K_ν) := L_W_lin.mkContinuous_norm_le (Real.sqrt_nonneg _) _
  obtain ⟨F, hFExt, hFNorm⟩ := exists_extension_norm_eq W L_W
  let u_lp : Lp ℝ 2 μ_ρ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ_ρ)).symm F
  have huLpNorm : ‖u_lp‖ ≤ Real.sqrt (2 * K_ν) := by
    dsimp only [u_lp]
    rw [LinearIsometryEquiv.norm_map, hFNorm]
    exact hLW_norm
  let u_m : ℝ × ℝ → ℝ := (Lp.aestronglyMeasurable u_lp).mk u_lp
  have humMeas : Measurable u_m := (Lp.aestronglyMeasurable u_lp).stronglyMeasurable_mk.measurable
  have humAE : (u_lp : ℝ × ℝ → ℝ) =ᵐ[μ_ρ] u_m := (Lp.aestronglyMeasurable u_lp).ae_eq_mk
  have humMemLp : MemLp u_m 2 μ_ρ := (Lp.memLp u_lp).ae_eq humAE
  have humSqLe : (1 / 2 : ℝ) * (∫ p : ℝ × ℝ, (u_m p) ^ 2 ∂μ_ρ) ≤ K_ν := by
    have hIntEq : (∫ p : ℝ × ℝ, (u_m p) ^ 2 ∂μ_ρ) = ‖u_lp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [humAE] with p hp
      rw [← hp, RCLike.inner_apply, conj_trivial, sq]
    rw [hIntEq]
    have hSq := pow_le_pow_left₀ (norm_nonneg u_lp) huLpNorm 2
    rw [Real.sq_sqrt (by positivity)] at hSq
    linarith only [hSq]
  refine ⟨u_m, humMeas, humMemLp, humSqLe, fun ψ hψ => ?_⟩
  let fW : W := ⟨dToLp ψ hψ, ψ, hψ, rfl⟩
  have hEvalW : F (dToLp ψ hψ) = L_ν ψ := by
    have h1 := hFExt fW
    change F (dToLp ψ hψ) = L_ν (Classical.choose fW.property) at h1
    obtain ⟨hψc, hEqc⟩ := Classical.choose_spec fW.property
    rw [h1]
    exact hLWellDef hψc hψ hEqc.symm
  have hInner : inner ℝ u_lp (dToLp ψ hψ) = L_ν ψ := by
    dsimp only [u_lp]
    rw [InnerProductSpace.toDual_symm_apply, hEvalW]
  rw [L2.inner_def] at hInner
  change L_ν ψ = _
  rw [← hInner]
  refine integral_congr_ae ?_
  filter_upwards [humAE, (hMemLpDeriv hψ).coeFn_toLp] with p hp1 hp2
  dsimp only [dToLp]
  rw [RCLike.inner_apply, conj_trivial, hp1, hp2, mul_comm]

/-! ### Step 2: Pushforward Identity, Rank Velocity, and Weak `∂_t G_inv = v` -/

/-- Exact tail inversion and pushforward identity `μ = (invertedHeight μ)_* Leb|_{(0, M)}`
for any compactly supported finite measure `μ` with continuous right tail. -/
theorem invertedHeight_tail_iff_and_map {M R : ℝ} {μ : Measure ℝ}
    (hM0 : 0 < M) (hR0 : 0 < R) (hTot : μ univ = ENNReal.ofReal M)
    (hSupp : μ (Icc (-R) R)ᶜ = 0) (hCont : Continuous (fun z : ℝ => μ.real (Ici z))) :
    (∀ y ∈ Ioo 0 M, invertedHeight μ y ∈ Icc (-R) R ∧ μ.real (Ici (invertedHeight μ y)) = y) ∧
    (∀ x : ℝ, ∀ y ∈ Ioo 0 M, x ≤ invertedHeight μ y ↔ y ≤ μ.real (Ici x)) ∧
    μ = Measure.map (invertedHeight μ) (volume.restrict (Ioo 0 M)) := by
  haveI : IsFiniteMeasure μ := ⟨by rw [hTot]; exact ENNReal.ofReal_lt_top⟩
  have hAnti : Antitone (fun z : ℝ => μ.real (Ici z)) :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
  have hLeft (x : ℝ) (hx : x ≤ -R) : μ.real (Ici x) = M := by
    have hComp : (Ici x)ᶜ ⊆ (Icc (-R) R)ᶜ := fun z hz hIn => hz (hx.trans hIn.1)
    have h0 : μ (Ici x)ᶜ = 0 := measure_mono_null hComp hSupp
    have hAdd := measure_add_measure_compl (s := Ici x) (μ := μ) measurableSet_Ici
    rw [h0, add_zero, hTot] at hAdd
    rw [measureReal_def, hAdd, ENNReal.toReal_ofReal hM0.le]
  have hRight (x : ℝ) (hx : R < x) : μ.real (Ici x) = 0 := by
    have hSub : Ici x ⊆ (Icc (-R) R)ᶜ := fun z hz hIn => by linarith only [hx, mem_Ici.mp hz, hIn.2]
    rw [measureReal_def, measure_mono_null hSub hSupp, ENNReal.toReal_zero]
  have hRangeAndEq (y : ℝ) (hy : y ∈ Ioo 0 M) :
      invertedHeight μ y ∈ Icc (-R) R ∧ μ.real (Ici (invertedHeight μ y)) = y := by
    rw [invertedHeight_of_pos _ hy.1]
    unfold upperTailQuantile
    let S : Set ℝ := {z : ℝ | y ≤ μ.real (Ici z)}
    have hMemL : -R ∈ S := by change y ≤ μ.real (Ici (-R)); rw [hLeft (-R) le_rfl]; exact hy.2.le
    have hBdd : BddAbove S := ⟨R, fun z hz => by
      by_contra! hGt
      have h0 := hRight z hGt
      change y ≤ μ.real (Ici z) at hz
      linarith only [hz, h0, hy.1]⟩
    have hIn : sSup S ∈ Icc (-R) R := ⟨le_csSup hBdd hMemL, csSup_le ⟨-R, hMemL⟩ fun z hz => by
      by_contra! hGt; have h0 := hRight z hGt; change y ≤ μ.real (Ici z) at hz; linarith only [hz, h0, hy.1]⟩
    have hGe : y ≤ μ.real (Ici (sSup S)) := by
      by_contra! hLt
      obtain ⟨δ, hδPos, hδ⟩ := Metric.continuousAt_iff.mp (hCont.continuousAt (x := sSup S))
        ((y - μ.real (Ici (sSup S))) / 2) (half_pos (sub_pos.mpr hLt))
      obtain ⟨z, hzS, hzGt⟩ := exists_lt_of_lt_csSup ⟨-R, hMemL⟩ (sub_lt_self (sSup S) hδPos)
      have hzLe : z ≤ sSup S := le_csSup hBdd hzS
      have hDist : dist z (sSup S) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hzLe)]; linarith only [hzGt]
      have hCl := hδ hDist
      rw [Real.dist_eq] at hCl
      have hAbs := (abs_lt.mp hCl).2
      change y ≤ μ.real (Ici z) at hzS
      linarith only [hzS, hAbs, hLt]
    have hLe : μ.real (Ici (sSup S)) ≤ y := by
      by_contra! hGt
      obtain ⟨δ, hδPos, hδ⟩ := Metric.continuousAt_iff.mp (hCont.continuousAt (x := sSup S))
        ((μ.real (Ici (sSup S)) - y) / 2) (half_pos (sub_pos.mpr hGt))
      have hDist : dist (sSup S + δ / 2) (sSup S) < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδPos)]; linarith only [hδPos]
      have hCl := hδ hDist
      rw [Real.dist_eq] at hCl
      have hAbs := (abs_lt.mp hCl).1
      have hInS : sSup S + δ / 2 ∈ S := by change y ≤ μ.real (Ici (sSup S + δ / 2)); linarith only [hAbs, hGt]
      have hLeS := le_csSup hBdd hInS
      linarith only [hLeS, hδPos]
    exact ⟨hIn, le_antisymm hLe hGe⟩
  have hIff (x : ℝ) (y : ℝ) (hy : y ∈ Ioo 0 M) :
      x ≤ invertedHeight μ y ↔ y ≤ μ.real (Ici x) := by
    constructor
    · intro hle
      have h1 := hAnti hle
      dsimp only at h1
      rwa [(hRangeAndEq y hy).2] at h1
    · intro hyx
      rw [invertedHeight_of_pos _ hy.1]
      unfold upperTailQuantile
      have hBdd : BddAbove {z : ℝ | y ≤ μ.real (Ici z)} := ⟨R, fun z hz => by
        by_contra! hGt; have h0 := hRight z hGt; change y ≤ μ.real (Ici z) at hz; linarith only [hz, h0, hy.1]⟩
      exact le_csSup hBdd hyx
  have hInvAnti : AntitoneOn (invertedHeight μ) (Ioo 0 M) := fun y₁ hy₁ y₂ hy₂ hy12 => by
    rw [hIff _ y₁ hy₁, (hRangeAndEq y₂ hy₂).2]; exact hy12
  have hInvMeas : AEMeasurable (invertedHeight μ) (volume.restrict (Ioo 0 M)) := by
    let g (y : ℝ) : ℝ := if y ∈ Ioo 0 M then invertedHeight μ y else if y ≤ 0 then R + 1 else -(R + 1)
    have hgAnti : Antitone g := fun a b hab => by
      dsimp only [g]
      by_cases ha : a ∈ Ioo 0 M <;> by_cases hb : b ∈ Ioo 0 M
      · rw [if_pos hb, if_pos ha]; exact hInvAnti ha hb hab
      · rw [if_neg hb, if_pos ha]
        by_cases hb0 : b ≤ 0
        · exfalso; linarith only [ha.1, hb0, hab]
        · rw [if_neg hb0]; linarith only [(hRangeAndEq a ha).1.1]
      · rw [if_pos hb, if_neg ha]
        by_cases ha0 : a ≤ 0
        · rw [if_pos ha0]; linarith only [(hRangeAndEq b hb).1.2]
        · exfalso; exact ha ⟨not_le.mp ha0, lt_of_le_of_lt hab hb.2⟩
      · rw [if_neg hb, if_neg ha]
        by_cases hb0 : b ≤ 0
        · rw [if_pos hb0, if_pos (hab.trans hb0)]
        · rw [if_neg hb0]
          by_cases ha0 : a ≤ 0
          · rw [if_pos ha0]; linarith only [hR0]
          · rw [if_neg ha0]
    refine hgAnti.measurable.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    dsimp only [g]; rw [if_pos hy]
  have hMapEq : μ = Measure.map (invertedHeight μ) (volume.restrict (Ioo 0 M)) := by
    have hMapTot : Measure.map (invertedHeight μ) (volume.restrict (Ioo 0 M)) univ = ENNReal.ofReal M := by
      rw [Measure.map_apply_of_aemeasurable hInvMeas MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    refine measure_eq_of_tallTailApprox (by rw [hTot]; exact ENNReal.ofReal_ne_top)
      (by rw [hMapTot]; exact ENNReal.ofReal_ne_top) fun ε hε z => ?_
    have hTailMap (w : ℝ) :
        (Measure.map (invertedHeight μ) (volume.restrict (Ioo 0 M))).real (Ici w) = μ.real (Ici w) := by
      rw [measureReal_def, Measure.map_apply_of_aemeasurable hInvMeas measurableSet_Ici,
        Measure.restrict_apply' measurableSet_Ioo]
      have hSet : invertedHeight μ ⁻¹' Ici w ∩ Ioo 0 M = Ioc 0 (μ.real (Ici w)) ∩ Ioo 0 M := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨hw, hy⟩; exact ⟨⟨hy.1, (hIff w y hy).mp hw⟩, hy⟩
        · rintro ⟨⟨_, hw⟩, hy⟩; exact ⟨(hIff w y hy).mpr hw, hy⟩
      have hTailLeM : μ.real (Ici w) ≤ M := by
        calc μ.real (Ici w) ≤ μ.real univ := measureReal_mono (subset_univ _)
          _ = M := by rw [measureReal_def, hTot, ENNReal.toReal_ofReal hM0.le]
      have hInterEq : Ioc 0 (μ.real (Ici w)) ∩ Ioo 0 M =
          if μ.real (Ici w) = M then Ioo 0 M else Ioc 0 (μ.real (Ici w)) := by
        split_ifs with hEq
        · rw [hEq]; ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨⟨h.1, h.2.le⟩, h⟩
        · have hLt : μ.real (Ici w) < M := lt_of_le_of_ne hTailLeM hEq
          ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
          · rintro ⟨h, _⟩; exact h
          · intro h; exact ⟨h, ⟨h.1, h.2.trans_lt hLt⟩⟩
      rw [hSet, hInterEq]
      split_ifs with hEq
      · rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hM0.le, hEq]
      · rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal measureReal_nonneg]
    dsimp only
    rw [hTailMap (z + ε), hTailMap (z - ε)]
    exact ⟨(sub_le_self _ hε.le).trans (hAnti (by linarith)),
      (hAnti (by linarith)).trans (le_add_of_nonneg_right hε.le)⟩
  exact ⟨hRangeAndEq, hIff, hMapEq⟩

/-- Continuity of `(t, x) ↦ (ν (clampUnitTime t)).real (Ici x)` on `Ioo 0 1 ×ˢ univ` for any
`TallBridgeRegularLimit L G H ν`. -/
theorem continuousOn_tail_of_regularLimit {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν) :
    ContinuousOn (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici p.2))
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨C_h, hChPos, hHolder⟩ := hReg.holder
  have hTailLip (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
      ∃ C_δ > (0 : ℝ), ∀ t ∈ Icc δ (1 - δ), ∀ x y : ℝ, x ≤ y →
        (ν (clampUnitTime t)).real (Ici x) - (ν (clampUnitTime t)).real (Ici y) ≤ C_δ * (y - x) := by
    obtain ⟨C_δ, hCδPos, hIntD⟩ := hReg.interiorDensity δ hδ
    refine ⟨C_δ, hCδPos, fun t ht x y hxy => ?_⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le.trans ht.1, ht.2.trans (by linarith [hδ.1])⟩
    have htc := clampUnitTime_eq ht01
    obtain ⟨ρt, _, hρtWD, hρtBnd⟩ :=
      hIntD (clampUnitTime t) (by rw [htc]; exact ht.1) (by rw [htc]; exact ht.2)
    haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    have hSub : (ν (clampUnitTime t)).real (Ici x) - (ν (clampUnitTime t)).real (Ici y) =
        (ν (clampUnitTime t)).real (Ico x y) := by
      have hAdd := measureReal_union (μ := ν (clampUnitTime t)) (s₁ := Ico x y) (s₂ := Ici y)
        (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2) measurableSet_Ici
      rw [Ico_union_Ici_eq_Ici hxy] at hAdd; linarith only [hAdd]
    rw [hSub, measureReal_def, hρtWD, withDensity_apply _ measurableSet_Ico]
    have hLe : (∫⁻ u in Ico x y, ENNReal.ofReal (ρt u)) ≤ ENNReal.ofReal (C_δ * (y - x)) := by
      calc (∫⁻ u in Ico x y, ENNReal.ofReal (ρt u))
          ≤ ∫⁻ _ in Ico x y, ENNReal.ofReal C_δ := lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hρtBnd u).2
        _ = ENNReal.ofReal C_δ * ENNReal.ofReal (y - x) := by rw [setLIntegral_const, Real.volume_Ico]
        _ = ENNReal.ofReal (C_δ * (y - x)) := (ENNReal.ofReal_mul hCδPos.le).symm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCδPos.le (sub_nonneg.mpr hxy)))
  intro ⟨t₀, x₀⟩ hp0
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := hp0.1
  let δ : ℝ := min t₀ (1 - t₀) / 2
  have hδPos : 0 < δ := half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
  have hδLt : δ < 1 / 2 := by
    have : min t₀ (1 - t₀) ≤ 1 / 2 := by
      by_cases h : t₀ ≤ 1 / 2
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    dsimp only [δ]; linarith
  obtain ⟨C_δ, hCδPos, hLip⟩ := hTailLip δ ⟨hδPos, hδLt⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let r₁ : ℝ := min (δ / 2) (ε / (4 * (C_δ + 1)))
  let r₂ : ℝ := (ε / (4 * (C_δ + 1) * C_h)) ^ (3 : ℝ)
  let r : ℝ := min r₁ r₂
  have hrPos : 0 < r := lt_min (lt_min (half_pos hδPos) (by positivity))
    (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨r, hrPos, fun ⟨t, x⟩ _ hDist => ?_⟩
  have hDistT : |t - t₀| < r := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hDist)
  have hDistX : |x - x₀| < r := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hDist)
  have ht₀Icc : t₀ ∈ Icc δ (1 - δ) :=
    ⟨by dsimp only [δ]; linarith [min_le_left t₀ (1 - t₀), ht₀.1],
     by dsimp only [δ]; linarith [min_le_right t₀ (1 - t₀), ht₀.2]⟩
  have htIcc : t ∈ Icc δ (1 - δ) := by
    have hAbs := abs_lt.mp (hDistT.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 : 2 * δ ≤ t₀ := by dsimp only [δ]; linarith [min_le_left t₀ (1 - t₀)]
    have h2 : 2 * δ ≤ 1 - t₀ := by dsimp only [δ]; linarith [min_le_right t₀ (1 - t₀)]
    exact ⟨by linarith, by linarith⟩
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hδPos.le.trans htIcc.1, htIcc.2.trans (by linarith)⟩
  have ht₀01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨hδPos.le.trans ht₀Icc.1, ht₀Icc.2.trans (by linarith)⟩
  haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
  have hAntiT : Antitone (fun z => (ν (clampUnitTime t)).real (Ici z)) :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
  have hXDiff : |(ν (clampUnitTime t)).real (Ici x) - (ν (clampUnitTime t)).real (Ici x₀)| ≤ C_δ * |x - x₀| := by
    by_cases hle : x ≤ x₀
    · rw [abs_of_nonneg (sub_nonneg.mpr (hAntiT hle)), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hLip t htIcc x x₀ hle
    · push_neg at hle
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hAntiT hle.le)), abs_of_nonneg (sub_nonneg.mpr hle.le)]
      exact hLip t htIcc x₀ x hle.le
  have hTDiff : |(ν (clampUnitTime t)).real (Ici x₀) - (ν (clampUnitTime t₀)).real (Ici x₀)| ≤
      (C_δ + 1) * (C_h * |t - t₀| ^ (1 / 3 : ℝ)) := by
    have hApp := hHolder (clampUnitTime t) (clampUnitTime t₀)
    rw [clampUnitTime_eq ht01, clampUnitTime_eq ht₀01, abs_sub_comm t₀ t] at hApp
    let η := C_h * |t - t₀| ^ (1 / 3 : ℝ)
    have hη0 : 0 ≤ η := mul_nonneg hChPos.le (Real.rpow_nonneg (abs_nonneg _) _)
    have hL1 : (ν (clampUnitTime t₀)).real (Ici x₀) - (ν (clampUnitTime t₀)).real (Ici (x₀ + η)) ≤ C_δ * η := by
      have := hLip t₀ ht₀Icc x₀ (x₀ + η) (by linarith); linarith only [this]
    have hL2 : (ν (clampUnitTime t₀)).real (Ici (x₀ - η)) - (ν (clampUnitTime t₀)).real (Ici x₀) ≤ C_δ * η := by
      have := hLip t₀ ht₀Icc (x₀ - η) x₀ (by linarith); linarith only [this]
    rw [abs_le]; exact ⟨by linarith only [(hApp x₀).1, hL1], by linarith only [(hApp x₀).2, hL2]⟩
  have hXSmall : C_δ * |x - x₀| < ε / 2 := by
    have hx1 : |x - x₀| < ε / (4 * (C_δ + 1)) := hDistX.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h1 : C_δ * |x - x₀| < (C_δ + 1) * (ε / (4 * (C_δ + 1))) :=
      mul_lt_mul' (by linarith) hx1 (abs_nonneg _) (by positivity)
    have h2 : (C_δ + 1) * (ε / (4 * (C_δ + 1))) = ε / 4 := by field_simp [(by positivity : C_δ + 1 ≠ 0)]
    linarith only [h1, h2, hε]
  have hTSmall : (C_δ + 1) * (C_h * |t - t₀| ^ (1 / 3 : ℝ)) < ε / 2 := by
    have ht1 : |t - t₀| < r₂ := hDistT.trans_le (min_le_right _ _)
    have hPow : |t - t₀| ^ (1 / 3 : ℝ) < ε / (4 * (C_δ + 1) * C_h) := by
      calc |t - t₀| ^ (1 / 3 : ℝ) < r₂ ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (abs_nonneg _) ht1 (by norm_num)
        _ = ε / (4 * (C_δ + 1) * C_h) := by dsimp only [r₂]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have h1 : (C_δ + 1) * (C_h * |t - t₀| ^ (1 / 3 : ℝ)) <
        (C_δ + 1) * (C_h * (ε / (4 * (C_δ + 1) * C_h))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hPow hChPos) (by positivity)
    have h2 : (C_δ + 1) * (C_h * (ε / (4 * (C_δ + 1) * C_h))) = ε / 4 := by
      field_simp [(by positivity : C_δ + 1 ≠ 0), hChPos.ne']
    linarith only [h1, h2, hε]
  rw [Real.dist_eq]
  have hTri := abs_sub_le ((ν (clampUnitTime t)).real (Ici x))
    ((ν (clampUnitTime t)).real (Ici x₀)) ((ν (clampUnitTime t₀)).real (Ici x₀))
  linarith only [hTri, hXDiff, hTDiff, hXSmall, hTSmall]

private theorem continuous_tail_slice {ν : UnitTime → Measure ℝ}
    (hC : ContinuousOn (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici p.2))
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun x : ℝ => (ν (clampUnitTime t)).real (Ici x)) :=
  ContinuousOn.comp_continuous
    (g := fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici p.2))
    (f := fun x : ℝ => (t, x)) hC
    (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)

set_option maxHeartbeats 1400000 in
/-- **Product-Space Pushforward Identity (`measurePreserving_invertedHeight`)**:
For any `TallBridgeRegularLimit L G H ν`, the space-time rank-to-height map
`Φ(t, y) := (t, invertedHeight (ν (clampUnitTime t)) y)` pushes
`volume.restrict (Ioo 0 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ)))` forward to `regularLimitWeightedMeasure ν`. -/
theorem measurePreserving_invertedHeight {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, G_inv p)
    AEMeasurable G_inv (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)) ∧
    AEMeasurable Φ (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)) ∧
    Measure.map Φ (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)) = regularLimitWeightedMeasure ν := by
  intro M G_inv Φ
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  obtain ⟨hρMeas, _, _, _, hρWD⟩ := regularLimitDensity_props hL hReg
  have hTailCont := continuousOn_tail_of_regularLimit hL hReg
  have hSliceCont (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Continuous (fun x : ℝ => (ν (clampUnitTime t)).real (Ici x)) :=
    continuous_tail_slice hTailCont ht
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    invertedHeight_tail_iff_and_map hM0 hRsPos (hReg.total _) (hSupp _) (hSliceCont t ht)
  -- Joint Borel measurability of `G_inv` on `Ioo 0 1 ×ˢ Ioo 0 M` via `{a ≤ G_inv(t, y)} = {y ≤ T(t, a)}`
  let G_cl : ℝ × ℝ → ℝ := (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M).indicator G_inv
  have hGclMeas : Measurable G_cl := by
    refine measurable_of_Ici fun a => ?_
    have hPre : G_cl ⁻¹' Ici a =
        ((Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M) ∩ {p : ℝ × ℝ | p.2 ≤ (ν (clampUnitTime p.1)).real (Ici a)}) ∪
        (if a ≤ 0 then (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)ᶜ else ∅) := by
      ext ⟨t, y⟩
      simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_setOf_eq, G_cl]
      by_cases hp : (t, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M
      · rw [Set.indicator_of_mem hp]
        constructor
        · intro ha; left; exact ⟨hp, (hSlice t hp.1).2.1 a y hp.2 |>.mp ha⟩
        · rintro (⟨_, hy⟩ | h)
          · exact (hSlice t hp.1).2.1 a y hp.2 |>.mpr hy
          · by_cases ha0 : a ≤ 0
            · rw [if_pos ha0] at h; exact absurd hp h
            · rw [if_neg ha0] at h; exact h.elim
      · rw [Set.indicator_of_notMem hp]
        split_ifs with ha0
        · simp [hp, ha0]
        · simp [hp, ha0]
    rw [hPre]
    refine MeasurableSet.union ?_ (by split_ifs; exact (measurableSet_Ioo.prod measurableSet_Ioo).compl; exact MeasurableSet.empty)
    have hTaCont : ContinuousOn (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici a) - p.2)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M) := by
      have hMap : MapsTo (fun p : ℝ × ℝ => (p.1, a)) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)
          (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun _ hp => ⟨hp.1, mem_univ a⟩
      exact (hTailCont.comp (continuousOn_fst.prodMk continuousOn_const) hMap).sub continuousOn_snd
    have hSetEq : (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M) ∩ {p : ℝ × ℝ | p.2 ≤ (ν (clampUnitTime p.1)).real (Ici a)} =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M) ∩ (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici a) - p.2) ⁻¹' Ici 0 := by
      ext p; simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ici, sub_nonneg]
    rw [hSetEq]
    have hOpen : IsOpen ((Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M) ∩
        (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici a) - p.2) ⁻¹' Iio 0) :=
      hTaCont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo) isOpen_Iio
    have hEqDiff : (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M) ∩ (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici a) - p.2) ⁻¹' Ici 0 =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M) \
          ((Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M) ∩ (fun p : ℝ × ℝ => (ν (clampUnitTime p.1)).real (Ici a) - p.2) ⁻¹' Iio 0) := by
      ext p; simp only [mem_inter_iff, mem_diff, mem_preimage, mem_Ici, mem_Iio, not_and, not_lt]
      constructor
      · rintro ⟨hp, h⟩; exact ⟨hp, fun _ => h⟩
      · rintro ⟨hp, h⟩; exact ⟨hp, h hp⟩
    rw [hEqDiff]
    exact (measurableSet_Ioo.prod measurableSet_Ioo).diff hOpen.measurableSet
  have hGMeas : AEMeasurable G_inv (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)) := by
    refine hGclMeas.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact Set.indicator_of_mem hp G_inv
  have hΦMeas : AEMeasurable Φ (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)) :=
    measurable_fst.aemeasurable.prodMk hGMeas
  -- Verify `Measure.map Φ (volume.restrict (Ioo 0 1 ×ˢ Ioo 0 M)) = regularLimitWeightedMeasure ν` on measurable sets
  let Φ_cl : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, G_cl p)
  have hΦclMeas : Measurable Φ_cl := measurable_fst.prodMk hGclMeas
  have hΦAE : Φ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)] Φ_cl := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    dsimp only [Φ, Φ_cl, G_cl]; rw [Set.indicator_of_mem hp]
  have hMapEq : Measure.map Φ (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)) = regularLimitWeightedMeasure ν := by
    rw [Measure.map_congr hΦAE]
    ext E hE
    rw [Measure.map_apply hΦclMeas hE]
    unfold regularLimitWeightedMeasure
    rw [withDensity_apply _ hE, Measure.restrict_restrict hE]
    have hPreMeas : MeasurableSet (Φ_cl ⁻¹' E) := hΦclMeas hE
    have hLhs : (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M)) (Φ_cl ⁻¹' E) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo 0 M, (Φ_cl ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y) := by
      rw [← lintegral_indicator_one hPreMeas, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact lintegral_prod (fun p => (Φ_cl ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞) p)
        (measurable_const.indicator hPreMeas).aemeasurable
    have hρMeas' : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (regularLimitDensity ν p.1 p.2)) :=
      hρMeas.ennreal_ofReal
    have hRhs' : (∫⁻ p in E ∩ (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ENNReal.ofReal (regularLimitDensity ν p.1 p.2)) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : ℝ, (E.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) * ENNReal.ofReal (regularLimitDensity ν t x) := by
      rw [← Measure.restrict_restrict hE, ← lintegral_indicator hE,
        Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod _ (hρMeas'.indicator hE).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      refine lintegral_congr fun x => ?_
      by_cases hx : (t, x) ∈ E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    rw [hLhs, hRhs']
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    let Et : Set ℝ := Prod.mk t ⁻¹' E
    have hEtMeas : MeasurableSet Et := (measurable_const.prodMk measurable_id) hE
    have hInvMeasT : AEMeasurable (invertedHeight (ν (clampUnitTime t))) (volume.restrict (Ioo 0 M)) := by
      refine (hGclMeas.comp ((measurable_const : Measurable fun _ : ℝ => t).prodMk measurable_id)).aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      dsimp only [G_cl]; exact Set.indicator_of_mem (show (t, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M from ⟨ht, hy⟩) G_inv
    have hEqL : (∫⁻ y in Ioo 0 M, (Φ_cl ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y)) =
        (volume.restrict (Ioo 0 M)) (invertedHeight (ν (clampUnitTime t)) ⁻¹' Et) := by
      have hSubEq : ∀ y ∈ Ioo 0 M, (Φ_cl ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y) =
          Et.indicator (1 : ℝ → ℝ≥0∞) (invertedHeight (ν (clampUnitTime t)) y) := fun y hy => by
        have hMem : (t, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M := ⟨ht, hy⟩
        by_cases hIn : (t, G_inv (t, y)) ∈ E
        · have h1 : (t, y) ∈ Φ_cl ⁻¹' E := by
            change (t, G_cl (t, y)) ∈ E; dsimp only [G_cl]; rwa [Set.indicator_of_mem hMem]
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show invertedHeight (ν (clampUnitTime t)) y ∈ Et from hIn)]; rfl
        · have h1 : (t, y) ∉ Φ_cl ⁻¹' E := by
            change (t, G_cl (t, y)) ∉ E; dsimp only [G_cl]; rwa [Set.indicator_of_mem hMem]
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show invertedHeight (ν (clampUnitTime t)) y ∉ Et from hIn)]
      have hIndM : AEMeasurable (Et.indicator (1 : ℝ → ℝ≥0∞))
          (Measure.map (invertedHeight (ν (clampUnitTime t))) (volume.restrict (Ioo 0 M))) :=
        (measurable_const.indicator hEtMeas).aemeasurable
      rw [setLIntegral_congr_fun measurableSet_Ioo hSubEq, ← lintegral_map' hIndM hInvMeasT,
        lintegral_indicator_one hEtMeas, Measure.map_apply_of_aemeasurable hInvMeasT hEtMeas]
    rw [hEqL, ← Measure.map_apply_of_aemeasurable hInvMeasT hEtMeas, ← (hSlice t ht).2.2,
      (hρWD t ht).2, withDensity_apply _ hEtMeas, ← lintegral_indicator hEtMeas]
    refine lintegral_congr fun x => ?_
    by_cases hx : (t, x) ∈ E
    · rw [Set.indicator_of_mem (show x ∈ Et from hx), Set.indicator_of_mem hx, one_mul]
    · rw [Set.indicator_of_notMem (show x ∉ Et from hx), Set.indicator_of_notMem hx, zero_mul]
  exact ⟨hGMeas, hΦMeas, hMapEq⟩

/-! ### Step 2b: Weak Continuity Equation for `T` and Weak Time-Derivative `∂_t G_inv = v` -/

/-- Helper: 1D smooth antiderivative `x ↦ ∫ r in a..x, ζ r` of a `C^∞` function is `C^∞`. -/
private lemma contDiff_intervalIntegral_right {ζ : ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ∫ r in a..x, ζ r) := by
  have hD (x : ℝ) : HasDerivAt (fun y : ℝ => ∫ r in a..y, ζ r) (ζ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hζ.continuous.intervalIntegrable a x)
      (hζ.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hζ.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hD x).differentiableAt, ?_⟩
  have hEq : deriv (fun y : ℝ => ∫ r in a..y, ζ r) = ζ := funext fun x => (hD x).deriv
  rw [hEq]
  exact hζ

/-- **Separable Weak Continuity Equation (`weak_dt_tail_separable`)**:
For any `θ ∈ C^∞_c(Ioo 0 1)` and `ζ ∈ C^∞_c(ℝ)`,
`∫ t in 0..1, θ t * ∫ x, u_m (t, x) * ρ t x * ζ x = -(∫ t in 0..1, deriv θ t * ∫ x, T t x * ζ x)`. -/
theorem weak_dt_tail_separable {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {u_m : ℝ × ℝ → ℝ} (_humMeas : Measurable u_m)
    (humMemLp : MemLp u_m 2 (regularLimitWeightedMeasure ν))
    (hVel : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ →
      (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
      (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) =
        ∫ p : ℝ × ℝ, u_m p * deriv (ψ p.1) p.2 ∂regularLimitWeightedMeasure ν)
    {θ ζ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (_hθComp : HasCompactSupport θ)
    (hθSub : tsupport θ ⊆ Ioo (0 : ℝ) 1)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζComp : HasCompactSupport ζ) :
    let ρ := regularLimitDensity ν
    (∫ t in (0 : ℝ)..1, θ t * (∫ x : ℝ, u_m (t, x) * ρ t x * ζ x)) =
      -(∫ t in (0 : ℝ)..1, deriv θ t * (∫ x : ℝ, (ν (clampUnitTime t)).real (Ici x) * ζ x)) := by
  intro ρ
  let μ_ρ := regularLimitWeightedMeasure ν
  haveI : IsFiniteMeasure μ_ρ := ⟨by rw [regularLimitWeightedMeasure_total hL hReg]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨R_s, hRsPos, hSuppν⟩ := hReg.compactSupport
  obtain ⟨hρMeas, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, _, hρWD⟩ := regularLimitDensity_props hL hReg
  obtain ⟨R_ζ0, hRζ0⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hζComp.isCompact.isBounded
  let R_ζ : ℝ := max (max R_s R_ρ) (max R_ζ0 0) + 2
  have hRζPos : 0 < R_ζ := by
    dsimp only [R_ζ]
    linarith [le_max_right (max R_s R_ρ) (max R_ζ0 0), le_max_right R_ζ0 0]
  have hRζGtS : R_s < R_ζ := by dsimp only [R_ζ]; linarith [le_max_left R_s R_ρ, le_max_left (max R_s R_ρ) (max R_ζ0 0)]
  have hRζGtρ : R_ρ < R_ζ := by dsimp only [R_ζ]; linarith [le_max_right R_s R_ρ, le_max_left (max R_s R_ρ) (max R_ζ0 0)]
  have hζZeroOut (x : ℝ) (hx : R_ζ - 1 < |x|) : ζ x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hMem => ?_
    have h1 := Metric.mem_closedBall.mp (hRζ0 hMem)
    rw [Real.dist_eq, sub_zero] at h1
    have hLe : R_ζ0 ≤ R_ζ - 2 := by dsimp only [R_ζ]; linarith [le_max_left R_ζ0 0, le_max_right (max R_s R_ρ) (max R_ζ0 0)]
    linarith only [h1, hLe, hx]
  let η : ContDiffBump (0 : ℝ) := ⟨R_ζ, R_ζ + 1, hRζPos, by linarith⟩
  let Z : ℝ → ℝ := fun x => η x * ∫ r in (-R_ζ)..x, ζ r
  have hZCD : ContDiff ℝ (⊤ : ℕ∞) Z := η.contDiff.mul (contDiff_intervalIntegral_right hζ (-R_ζ))
  have hZSupp (x : ℝ) (hx : R_ζ + 1 < |x|) : Z x = 0 := by
    have hNot : x ∉ tsupport η := by
      rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change ¬ |x| ≤ R_ζ + 1; linarith
    dsimp only [Z]; rw [image_eq_zero_of_notMem_tsupport hNot, zero_mul]
  let ψ : ℝ → ℝ → ℝ := fun t x => θ t * Z x
  have hψTest : SmoothCompactTest ψ :=
    smoothCompactTest_of_contDiffTop (R := R_ζ + 1) (by positivity)
      ((hθ.comp contDiff_fst).mul (hZCD.comp contDiff_snd))
      (fun t x hx => by dsimp only [ψ]; rw [hZSupp x hx, mul_zero])
  have hθ0 : θ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hθSub h).1.ne rfl
  have hθ1 : θ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hθSub h).2.ne rfl
  have hZDeriv (x : ℝ) (hx : |x| < R_ζ) : deriv Z x = ζ x := by
    have hEv : Z =ᶠ[𝓝 x] fun y => ∫ r in (-R_ζ)..y, ζ r := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
      dsimp only [Z]
      rw [η.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hy.le), one_mul]
    rw [hEv.deriv_eq]
    exact (intervalIntegral.integral_hasDerivAt_right (hζ.continuous.intervalIntegrable (-R_ζ) x)
      (hζ.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hζ.continuous.continuousAt).deriv
  have hZEq (x : ℝ) (hx : |x| ≤ R_s) : Z x = ∫ r in (-R_ζ)..x, ζ r := by
    dsimp only [Z]
    rw [η.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; linarith only [hx, hRζGtS]), one_mul]
  -- Evaluate `∫ x, Z x ∂ν_t = ∫ r, T t r * ζ r` via Fubini for every `t ∈ [0, 1]`
  have hZIntNu (t : ℝ) : (∫ x : ℝ, Z x ∂ν (clampUnitTime t)) =
      ∫ r : ℝ, (ν (clampUnitTime t)).real (Ici r) * ζ r := by
    haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    have hMemS : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
    have hEq1 : (∫ x : ℝ, Z x ∂ν (clampUnitTime t)) =
        ∫ x : ℝ, (∫ r in Icc (-R_ζ) R_ζ, if r ≤ x then ζ r else 0) ∂ν (clampUnitTime t) := by
      refine integral_congr_ae (hMemS.mono fun x hx => ?_)
      dsimp only
      rw [hZEq x (abs_le.mpr hx), intervalIntegral.integral_of_le (by linarith only [hx.1, hRζGtS]),
        setIntegral_congr_set Ioc_ae_eq_Icc]
      have hSub : Icc (-R_ζ) x ⊆ Icc (-R_ζ) R_ζ := fun r hr => ⟨hr.1, hr.2.trans (by linarith only [hx.2, hRζGtS])⟩
      rw [← Measure.restrict_restrict_of_subset hSub, ← integral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      by_cases hrx : r ≤ x
      · rw [Set.indicator_of_mem (show r ∈ Icc (-R_ζ) x from ⟨hr.1, hrx⟩), if_pos hrx]
      · have hNot : r ∉ Icc (-R_ζ) x := fun h => hrx h.2
        rw [Set.indicator_of_notMem hNot, if_neg hrx]
    rw [hEq1]
    have hIntProd : Integrable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ζ p.2 else 0)
        ((ν (clampUnitTime t)).prod (volume.restrict (Icc (-R_ζ) R_ζ))) := by
      haveI : IsFiniteMeasure (volume.restrict (Icc (-R_ζ) R_ζ)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      obtain ⟨Mζ, hMζ⟩ := ((isCompact_Icc (a := -R_ζ) (b := R_ζ)).image hζ.continuous.norm).bddAbove
      have hMeas : Measurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ζ p.2 else 0) :=
        Measurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet
          (hζ.continuous.measurable.comp measurable_snd) measurable_const
      refine (integrable_const (max Mζ 0)).mono' hMeas.aestronglyMeasurable ?_
      have hAE2 : ∀ᵐ p : ℝ × ℝ ∂((ν (clampUnitTime t)).prod (volume.restrict (Icc (-R_ζ) R_ζ))),
          p.2 ∈ Icc (-R_ζ) R_ζ :=
        (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)).mpr
          (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc)
      filter_upwards [hAE2] with p hp
      split_ifs
      · exact (hMζ ⟨p.2, hp, rfl⟩).trans (le_max_left _ 0)
      · rw [norm_zero]; exact le_max_right _ 0
    rw [integral_integral_swap hIntProd]
    have hInner (r : ℝ) : (∫ x : ℝ, (if r ≤ x then ζ r else 0) ∂ν (clampUnitTime t)) =
        (ν (clampUnitTime t)).real (Ici r) * ζ r := by
      have hEq : (fun x : ℝ => if r ≤ x then ζ r else 0) = (Ici r).indicator (fun _ => ζ r) := by
        funext x; by_cases h : r ≤ x
        · rw [if_pos h, Set.indicator_of_mem (mem_Ici.mpr h)]
        · rw [if_neg h, Set.indicator_of_notMem (by simpa only [mem_Ici] using h)]
      rw [hEq, integral_indicator_const _ measurableSet_Ici, smul_eq_mul]
    simp_rw [hInner]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
      have hOut : R_ζ - 1 < |r| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hr; rw [lt_abs]
        rcases hr with h | h; exact Or.inr (by linarith); exact Or.inl (by linarith)
      rw [hζZeroOut r hOut, mul_zero]
  -- Apply `hVel ψ hψTest` and simplify both sides
  have hMain := hVel ψ hψTest
  have hLHS : (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
      (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) =
      -(∫ t in (0 : ℝ)..1, deriv θ t * (∫ x : ℝ, (ν (clampUnitTime t)).real (Ici x) * ζ x)) := by
    have h1 : (∫ x, ψ 1 x ∂ν unitTimeOne) = 0 := by simp [ψ, hθ1]
    have h0 : (∫ x, ψ 0 x ∂ν unitTimeZero) = 0 := by simp [ψ, hθ0]
    have hT (t : ℝ) : (∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) =
        deriv θ t * (∫ x : ℝ, (ν (clampUnitTime t)).real (Ici x) * ζ x) := by
      have hd (x : ℝ) : deriv (fun s => ψ s x) t = deriv θ t * Z x := by
        dsimp only [ψ]
        exact deriv_mul_const (hθ.differentiable (by simp) t) (Z x)
      simp_rw [hd, integral_const_mul, hZIntNu t]
    rw [h1, h0, sub_self, zero_sub]
    congr 1; exact intervalIntegral.integral_congr fun t _ => hT t
  have hRHS : (∫ p : ℝ × ℝ, u_m p * deriv (ψ p.1) p.2 ∂μ_ρ) =
      ∫ t in (0 : ℝ)..1, θ t * (∫ x : ℝ, u_m (t, x) * ρ t x * ζ x) := by
    have hDψ (t x : ℝ) : deriv (ψ t) x = θ t * deriv Z x := by
      dsimp only [ψ]; exact deriv_const_mul (θ t) (hZCD.differentiable (by simp) x)
    have hρMeas' : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (ρ p.1 p.2)) := hρMeas.ennreal_ofReal
    have hIntProd : Integrable (fun p : ℝ × ℝ => (u_m p * deriv (ψ p.1) p.2) * ρ p.1 p.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
      obtain ⟨Bψ, hBψ0, hBψ⟩ := hψTest.uniform_bounds
      have hMemLpD : MemLp (fun p : ℝ × ℝ => deriv (ψ p.1) p.2) 2 μ_ρ := by
        refine MemLp.of_bound hψTest.hCont1.aestronglyMeasurable Bψ ?_
        have hMemT : ∀ᵐ p ∂μ_ρ, p.1 ∈ Icc (0 : ℝ) 1 := by
          rw [ae_iff]
          change μ_ρ (Prod.fst ⁻¹' Icc (0 : ℝ) 1)ᶜ = 0
          unfold μ_ρ regularLimitWeightedMeasure
          rw [withDensity_apply _ (measurable_fst measurableSet_Icc).compl,
            Measure.restrict_restrict (measurable_fst measurableSet_Icc).compl]
          exact setLIntegral_eq_zero ((measurable_fst measurableSet_Icc).compl.inter
            (measurableSet_Ioo.prod MeasurableSet.univ)) fun p hp => absurd (Ioo_subset_Icc_self hp.2.1) hp.1
        filter_upwards [hMemT] with p hp; rw [Real.norm_eq_abs]; exact (hBψ p.1 hp p.2).2.1
      have hIntμ : Integrable (fun p : ℝ × ℝ => u_m p * deriv (ψ p.1) p.2) μ_ρ :=
        humMemLp.integrable_mul hMemLpD
      have hIntWD := (integrable_withDensity_iff hρMeas'
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hIntμ
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hIntWD
      refine hIntWD.congr (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hρNN p.1 p.2)]
    rw [show μ_ρ = (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))).withDensity
        (fun p => ENNReal.ofReal (ρ p.1 p.2)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hρMeas' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hEqS : (fun p : ℝ × ℝ => (ENNReal.ofReal (ρ p.1 p.2)).toReal • (u_m p * deriv (ψ p.1) p.2)) =
        fun p => (u_m p * deriv (ψ p.1) p.2) * ρ p.1 p.2 := funext fun p => by
      dsimp only [ρ]
      rw [ENNReal.toReal_ofReal (hρNN p.1 p.2), smul_eq_mul]; ring
    rw [hEqS, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod _ hIntProd, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [ρ]
    by_cases hx : |x| ≤ R_ρ
    · rw [hDψ t x, hZDeriv x (hx.trans_lt hRζGtρ)]; ring
    · rw [hρSupp t x (Or.inr (lt_of_not_ge hx))]; ring
  rw [hLHS, hRHS] at hMain
  exact hMain.symm

set_option maxHeartbeats 600000 in
/-- 1D product-kernel mollification converges in `L²` for any `h ∈ L²(ℝ × ℝ)`. -/
theorem sepMollify_L2_tendsto {α β : ℕ → ContDiffBump (0 : ℝ)}
    (hα : Tendsto (fun k => (α k).rOut) atTop (𝓝 0))
    (hβ : Tendsto (fun k => (β k).rOut) atTop (𝓝 0))
    {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 volume) :
    let K (k : ℕ) (p : ℝ × ℝ) : ℝ := (α k).normed volume p.1 * (β k).normed volume p.2
    let M (k : ℕ) (p : ℝ × ℝ) : ℝ := ∫ q : ℝ × ℝ, K k q * h (p - q)
    Tendsto (fun k => ∫ p : ℝ × ℝ, (M k p - h p) ^ 2) atTop (𝓝 0) := by
  intro K M
  have hKInt1 (k : ℕ) : (∫ q : ℝ × ℝ, K k q) = 1 := by
    have hProd : Integrable (fun q : ℝ × ℝ => (α k).normed volume q.1 * (β k).normed volume q.2) (volume.prod volume) :=
      ((α k).integrable_normed (μ := volume)).mul_prod ((β k).integrable_normed (μ := volume))
    rw [Measure.volume_eq_prod, integral_prod _ hProd]
    simp_rw [integral_const_mul, (β k).integral_normed (μ := volume), mul_one]
    exact (α k).integral_normed (μ := volume)
  have hKNN (k : ℕ) (q : ℝ × ℝ) : 0 ≤ K k q :=
    mul_nonneg ((α k).nonneg_normed (μ := volume) q.1) ((β k).nonneg_normed (μ := volume) q.2)
  have hKInt (k : ℕ) : Integrable (K k) volume := by
    rw [Measure.volume_eq_prod]
    exact ((α k).integrable_normed (μ := volume)).mul_prod ((β k).integrable_normed (μ := volume))
  have hKSupp (k : ℕ) (q : ℝ × ℝ) (hq : max (α k).rOut (β k).rOut < ‖q‖) : K k q = 0 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hq
    dsimp only [K]
    rcases hq with h1 | h2
    · have hNot : q.1 ∉ tsupport ((α k).normed volume) := by
        rw [(α k).tsupport_normed_eq (μ := volume), Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact not_le.mpr ((le_max_left _ _).trans_lt h1)
      rw [image_eq_zero_of_notMem_tsupport hNot, zero_mul]
    · have hNot : q.2 ∉ tsupport ((β k).normed volume) := by
        rw [(β k).tsupport_normed_eq (μ := volume), Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact not_le.mpr ((le_max_right _ _).trans_lt h2)
      rw [image_eq_zero_of_notMem_tsupport hNot, mul_zero]
  -- L² contraction `∫ (M k f)² ≤ ∫ f²` via Cauchy–Schwarz + Tonelli
  have hContr (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 volume) :
      MemLp (fun p => ∫ q : ℝ × ℝ, K k q * f (p - q)) 2 volume ∧
      (∫ p : ℝ × ℝ, (∫ q : ℝ × ℝ, K k q * f (p - q)) ^ 2) ≤ ∫ p : ℝ × ℝ, (f p) ^ 2 := by
    have hKCont : Continuous (K k) :=
      (((α k).continuous_normed (μ := volume)).comp continuous_fst).mul
        (((β k).continuous_normed (μ := volume)).comp continuous_snd)
    have hKComp : HasCompactSupport (K k) :=
      (isCompact_closedBall (0 : ℝ × ℝ) (max (α k).rOut (β k).rOut)).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun q hq => by
          by_contra hNot; apply Function.mem_support.mp hq
          refine hKSupp k q ?_
          simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hNot) Metric.isClosed_closedBall)
    have hProdSq : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => K k pq.2 * (f (pq.1 - pq.2)) ^ 2) (volume.prod volume) := by
      have hSqInt : Integrable (fun p : ℝ × ℝ => (f p) ^ 2) volume := hf.integrable_sq
      have hSwap : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => K k pq.1 * (f pq.2) ^ 2) (volume.prod volume) :=
        (hKInt k).mul_prod hSqInt
      have hMP : MeasurePreserving (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (pq.2, pq.1 - pq.2))
          (volume.prod volume) (volume.prod volume) := by
        have hS := Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure (ℝ × ℝ)))
        have hT : MeasurePreserving (fun qp : (ℝ × ℝ) × (ℝ × ℝ) => (qp.1, qp.2 - qp.1))
            (volume.prod volume) (volume.prod volume) := by
          refine ⟨by fun_prop, ?_⟩
          ext E hE
          rw [Measure.map_apply (by fun_prop) hE, Measure.prod_apply ((by fun_prop : Measurable _ ) hE),
            Measure.prod_apply hE]
          refine lintegral_congr fun q => ?_
          have hPre : Prod.mk q ⁻¹' ((fun qp : (ℝ × ℝ) × (ℝ × ℝ) => (qp.1, qp.2 - qp.1)) ⁻¹' E) =
              (fun p => p - q) ⁻¹' (Prod.mk q ⁻¹' E) := rfl
          rw [hPre]
          exact (measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) q).measure_preimage
            ((measurable_const.prodMk measurable_id) hE).nullMeasurableSet
        exact hT.comp hS
      have hComp : Integrable ((fun pq : (ℝ × ℝ) × (ℝ × ℝ) => K k pq.1 * (f pq.2) ^ 2) ∘
          (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (pq.2, pq.1 - pq.2))) (volume.prod volume) :=
        memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hSwap).comp_measurePreserving hMP)
      exact hComp
    have hPtCS (p : ℝ × ℝ) (hp : Integrable (fun q : ℝ × ℝ => K k q * (f (p - q)) ^ 2) volume) :
        (∫ q : ℝ × ℝ, K k q * f (p - q)) ^ 2 ≤ ∫ q : ℝ × ℝ, K k q * (f (p - q)) ^ 2 := by
      have hSq1 : Integrable (fun q : ℝ × ℝ => Real.sqrt (K k q) ^ 2) volume :=
        (hKInt k).congr (Eventually.of_forall fun q => (Real.sq_sqrt (hKNN k q)).symm)
      have hSq2 : Integrable (fun q : ℝ × ℝ => (Real.sqrt (K k q) * f (p - q)) ^ 2) volume :=
        hp.congr (Eventually.of_forall fun q => by dsimp only; rw [mul_pow, Real.sq_sqrt (hKNN k q)])
      have hML1 : MemLp (fun q => Real.sqrt (K k q)) 2 volume :=
        memLp_two_iff_integrable_sq (hKCont.sqrt.aestronglyMeasurable) |>.mpr hSq1
      have hML2 : MemLp (fun q => Real.sqrt (K k q) * f (p - q)) 2 volume :=
        memLp_two_iff_integrable_sq (hKCont.sqrt.aestronglyMeasurable.mul
          (hf.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left volume p))) |>.mpr hSq2
      have hEq : (∫ q : ℝ × ℝ, K k q * f (p - q)) =
          ∫ q : ℝ × ℝ, Real.sqrt (K k q) * (Real.sqrt (K k q) * f (p - q)) :=
        integral_congr_ae (Eventually.of_forall fun q => by
          dsimp only; rw [← mul_assoc, Real.mul_self_sqrt (hKNN k q)])
      rw [hEq]
      have hCS := abs_real_inner_le_norm (hML1.toLp _) (hML2.toLp _)
      have hI1 : inner ℝ (hML1.toLp _) (hML2.toLp _) =
          ∫ q : ℝ × ℝ, Real.sqrt (K k q) * (Real.sqrt (K k q) * f (p - q)) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hML1.coeFn_toLp, hML2.coeFn_toLp] with q hq1 hq2
        rw [RCLike.inner_apply, conj_trivial, hq1, hq2, mul_comm]
      have hN1 : ‖hML1.toLp (fun q => Real.sqrt (K k q))‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hKInt1 k]
        refine integral_congr_ae ?_
        filter_upwards [hML1.coeFn_toLp] with q hq
        rw [RCLike.inner_apply, conj_trivial, hq, Real.mul_self_sqrt (hKNN k q)]
      have hN2 : ‖hML2.toLp (fun q => Real.sqrt (K k q) * f (p - q))‖ ^ 2 =
          ∫ q : ℝ × ℝ, K k q * (f (p - q)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hML2.coeFn_toLp] with q hq
        rw [RCLike.inner_apply, conj_trivial, hq, ← sq, mul_pow, Real.sq_sqrt (hKNN k q)]
      rw [hI1] at hCS
      have hSq := pow_le_pow_left₀ (abs_nonneg _) hCS 2
      rw [sq_abs, mul_pow, hN1, one_mul, hN2] at hSq
      exact hSq
    have hMeasM : AEStronglyMeasurable (fun p : ℝ × ℝ => ∫ q : ℝ × ℝ, K k q * f (p - q)) volume :=
      (hKComp.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hKCont (hf.locallyIntegrable one_le_two)).aestronglyMeasurable
    have hDomInt : Integrable (fun p : ℝ × ℝ => ∫ q : ℝ × ℝ, K k q * (f (p - q)) ^ 2) volume :=
      hProdSq.integral_prod_left
    have hMSqInt : Integrable (fun p : ℝ × ℝ => (∫ q : ℝ × ℝ, K k q * f (p - q)) ^ 2) volume :=
      hDomInt.mono' (hMeasM.pow 2) ((hProdSq.prod_right_ae).mono fun p hp => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hPtCS p hp)
    refine ⟨(memLp_two_iff_integrable_sq hMeasM).mpr hMSqInt, ?_⟩
    calc (∫ p : ℝ × ℝ, (∫ q : ℝ × ℝ, K k q * f (p - q)) ^ 2)
        ≤ ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, K k q * (f (p - q)) ^ 2 :=
          integral_mono_ae hMSqInt hDomInt ((hProdSq.prod_right_ae).mono fun p hp => hPtCS p hp)
      _ = ∫ q : ℝ × ℝ, ∫ p : ℝ × ℝ, K k q * (f (p - q)) ^ 2 := integral_integral_swap hProdSq
      _ = ∫ q : ℝ × ℝ, K k q * ∫ p : ℝ × ℝ, (f p) ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          dsimp only
          rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun p => (f p) ^ 2) q]
      _ = ∫ p : ℝ × ℝ, (f p) ^ 2 := by rw [integral_mul_const, hKInt1 k, one_mul]
  -- Conclude `M k → h` in `L²` by approximating `h` with `g ∈ C_c(ℝ × ℝ)`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hEpsPos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt (ε / 12)) := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨g, hgSupp, hgDiff, hgCont, hgLp⟩ := hh.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hEpsPos.ne'
  have hgDiffSq : (∫ p : ℝ × ℝ, (h p - g p) ^ 2) ≤ ε / 12 := by
    have hSubLp : MemLp (h - g) 2 volume := hh.sub hgLp
    have hNorm : ‖hSubLp.toLp (h - g)‖ ≤ Real.sqrt (ε / 12) := by
      rw [Lp.norm_def, eLpNorm_congr_ae hSubLp.coeFn_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgDiff).trans_eq (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
    have hSq : (∫ p : ℝ × ℝ, (h p - g p) ^ 2) = ‖hSubLp.toLp (h - g)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hSubLp.coeFn_toLp] with p hp
      rw [RCLike.inner_apply, conj_trivial, hp, Pi.sub_apply, sq]
    rw [hSq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (Real.sq_sqrt (by positivity))
  obtain ⟨R_g, hRg⟩ := hgSupp.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  let R₁ := max R_g 0 + 1
  have hVolFin : volume (Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1)) < ⊤ := MeasureTheory.measure_closedBall_lt_top
  let V := volume.real (Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1)) + 1
  have hVPos : 0 < V := by
    dsimp only [V]; linarith only [measureReal_nonneg (μ := volume) (s := Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1))]
  have hUC := Metric.uniformContinuous_iff.mp (hgSupp.uniformContinuous_of_continuous hgCont)
  obtain ⟨η, hηPos, hη⟩ := hUC (Real.sqrt (ε / (12 * V))) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hα (min 1 η) (lt_min zero_lt_one hηPos)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hβ (min 1 η) (lt_min zero_lt_one hηPos)
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  have hOut1 : max (α k).rOut (β k).rOut < min 1 η := max_lt
    (by have := hN₁ k ((le_max_left _ _).trans hk); rwa [Real.dist_eq, sub_zero, abs_of_pos (α k).rOut_pos] at this)
    (by have := hN₂ k ((le_max_right _ _).trans hk); rwa [Real.dist_eq, sub_zero, abs_of_pos (β k).rOut_pos] at this)
  have hSubM (p : ℝ × ℝ) : M k p - (∫ q : ℝ × ℝ, K k q * g (p - q)) = ∫ q : ℝ × ℝ, K k q * (h - g) (p - q) := by
    dsimp only [M, Pi.sub_apply]
    have hKCont : Continuous (K k) :=
      (((α k).continuous_normed (μ := volume)).comp continuous_fst).mul
        (((β k).continuous_normed (μ := volume)).comp continuous_snd)
    have hKComp : HasCompactSupport (K k) :=
      (isCompact_closedBall (0 : ℝ × ℝ) (max (α k).rOut (β k).rOut)).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun q hq => by
          by_contra hNot; apply Function.mem_support.mp hq
          refine hKSupp k q ?_
          simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hNot) Metric.isClosed_closedBall)
    have h1 : Integrable (fun q => K k q * h (p - q)) volume :=
      hKComp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hKCont (hh.locallyIntegrable one_le_two) p
    have h2 : Integrable (fun q => K k q * g (p - q)) volume :=
      hKComp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hKCont (hgLp.locallyIntegrable one_le_two) p
    rw [← integral_sub h1 h2]; exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have hTerm1 := (hContr k (hh.sub hgLp)).2.trans hgDiffSq
  have hTerm2 : (∫ p : ℝ × ℝ, ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) ^ 2) ≤ ε / 12 := by
    have hZeroOut (p : ℝ × ℝ) (hp : p ∉ Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1)) :
        (∫ q : ℝ × ℝ, K k q * g (p - q)) - g p = 0 := by
      have hDistP : R₁ + 1 < ‖p‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hp
      have hg0 (q : ℝ × ℝ) (hq : ‖q‖ ≤ max (α k).rOut (β k).rOut) : g (p - q) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hMem => ?_
        have h1 : ‖p - q‖ < R_g := by simpa only [Metric.mem_ball, dist_zero_right] using hRg hMem
        have h2 : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by calc ‖p‖ = ‖(p - q) + q‖ := by rw [sub_add_cancel]
          _ ≤ ‖p - q‖ + ‖q‖ := norm_add_le _ _
        have h3 : max (α k).rOut (β k).rOut < 1 := hOut1.trans_le (min_le_left _ _)
        dsimp only [R₁] at hDistP; linarith only [h1, h2, h3, hq, hDistP, le_max_left R_g 0]
      have hGp : g p = 0 := by simpa only [sub_zero] using hg0 0 (by rw [norm_zero]; exact le_max_of_le_left (α k).rOut_pos.le)
      have hMp : (∫ q : ℝ × ℝ, K k q * g (p - q)) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
        dsimp only [Pi.zero_apply]
        by_cases hq : ‖q‖ ≤ max (α k).rOut (β k).rOut
        · rw [hg0 q hq, mul_zero]
        · rw [hKSupp k q (lt_of_not_ge hq), zero_mul]
      rw [hMp, hGp, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1))
      (fun p hp => by rw [hZeroOut p hp, zero_pow two_ne_zero])]
    have hPt (p : ℝ × ℝ) : ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) ^ 2 ≤ ε / (12 * V) := by
      have hDiffEq : (∫ q : ℝ × ℝ, K k q * g (p - q)) - g p = ∫ q : ℝ × ℝ, K k q * (g (p - q) - g p) := by
        have hKCont : Continuous (K k) :=
          (((α k).continuous_normed (μ := volume)).comp continuous_fst).mul
            (((β k).continuous_normed (μ := volume)).comp continuous_snd)
        have hKComp : HasCompactSupport (K k) :=
          (isCompact_closedBall (0 : ℝ × ℝ) (max (α k).rOut (β k).rOut)).of_isClosed_subset (isClosed_tsupport _)
            (closure_minimal (fun q hq => by
              by_contra hNot; apply Function.mem_support.mp hq
              refine hKSupp k q ?_
              simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hNot) Metric.isClosed_closedBall)
        have h1 : Integrable (fun q => K k q * g (p - q)) volume :=
          hKComp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hKCont (hgLp.locallyIntegrable one_le_two) p
        have h2 : Integrable (fun q => K k q * g p) volume := (hKInt k).mul_const (g p)
        have hSub := integral_sub h1 h2
        rw [integral_mul_const, hKInt1 k, one_mul] at hSub
        rw [← hSub]; exact integral_congr_ae (Eventually.of_forall fun q => by ring)
      have hAbsLe : |(∫ q : ℝ × ℝ, K k q * g (p - q)) - g p| ≤ Real.sqrt (ε / (12 * V)) := by
        rw [hDiffEq, ← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        have hBnd : Integrable (fun q => K k q * Real.sqrt (ε / (12 * V))) volume := (hKInt k).mul_const _
        have hLe : (∫ q : ℝ × ℝ, ‖K k q * (g (p - q) - g p)‖) ≤ ∫ q : ℝ × ℝ, K k q * Real.sqrt (ε / (12 * V)) := by
          refine integral_mono ?_ hBnd fun q => ?_
          · have hKCont : Continuous (K k) :=
              (((α k).continuous_normed (μ := volume)).comp continuous_fst).mul
                (((β k).continuous_normed (μ := volume)).comp continuous_snd)
            have hKComp : HasCompactSupport (K k) :=
              (isCompact_closedBall (0 : ℝ × ℝ) (max (α k).rOut (β k).rOut)).of_isClosed_subset (isClosed_tsupport _)
                (closure_minimal (fun q hq => by
                  by_contra hNot; apply Function.mem_support.mp hq
                  refine hKSupp k q ?_
                  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hNot) Metric.isClosed_closedBall)
            exact ((hKComp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hKCont (hgLp.locallyIntegrable one_le_two) p).sub
              ((hKInt k).mul_const (g p)) |>.congr (Eventually.of_forall fun q => by
                simp only [Pi.sub_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring)).norm
          · by_cases hq : ‖q‖ ≤ max (α k).rOut (β k).rOut
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKNN k q)]
              refine mul_le_mul_of_nonneg_left ?_ (hKNN k q)
              have hDist : dist (p - q) p < η := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact hq.trans_lt (hOut1.trans_le (min_le_right _ _))
              have hCl := hη hDist; rw [Real.dist_eq] at hCl; exact hCl.le
            · rw [hKSupp k q (lt_of_not_ge hq), zero_mul, norm_zero, zero_mul]
        rw [integral_mul_const, hKInt1 k, one_mul] at hLe
        exact hLe
      calc ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) ^ 2 = |(∫ q : ℝ × ℝ, K k q * g (p - q)) - g p| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (ε / (12 * V))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbsLe 2
        _ = ε / (12 * V) := Real.sq_sqrt (by positivity)
    have hIntDiff : IntegrableOn (fun p => ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) ^ 2)
        (Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1)) :=
      (((hContr k hgLp).1.sub hgLp).integrable_sq).integrableOn
    refine (setIntegral_mono_on hIntDiff (integrableOn_const (hs := hVolFin.ne)) measurableSet_closedBall fun p _ => hPt p).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    dsimp only [V]; nlinarith only [hε, measureReal_nonneg (μ := volume) (s := Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1))]
  have hPt3 (p : ℝ × ℝ) : (M k p - h p) ^ 2 ≤
      3 * (((∫ q : ℝ × ℝ, K k q * (h - g) (p - q)) ^ 2 + ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) ^ 2) + (h p - g p) ^ 2) := by
    have hSplit : M k p - h p = (∫ q : ℝ × ℝ, K k q * (h - g) (p - q)) +
        ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) - (h p - g p) := by rw [← hSubM p]; ring
    rw [hSplit]
    nlinarith only [sq_nonneg ((∫ q : ℝ × ℝ, K k q * (h - g) (p - q)) - ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p)),
      sq_nonneg ((∫ q : ℝ × ℝ, K k q * (h - g) (p - q)) + (h p - g p)),
      sq_nonneg (((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) + (h p - g p))]
  have hI0 : Integrable (fun p : ℝ × ℝ => (M k p - h p) ^ 2) volume := ((hContr k hh).1.sub hh).integrable_sq
  have hI1 : Integrable (fun p : ℝ × ℝ => (∫ q : ℝ × ℝ, K k q * (h - g) (p - q)) ^ 2) volume := (hContr k (hh.sub hgLp)).1.integrable_sq
  have hI2 : Integrable (fun p : ℝ × ℝ => ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) ^ 2) volume := ((hContr k hgLp).1.sub hgLp).integrable_sq
  have hI3 : Integrable (fun p : ℝ × ℝ => (h p - g p) ^ 2) volume := (hh.sub hgLp).integrable_sq
  have hSumLe : (∫ p : ℝ × ℝ, (M k p - h p) ^ 2) ≤ 3 * (ε / 12 + ε / 12 + ε / 12) := by
    have hI12 : Integrable (fun p : ℝ × ℝ => (∫ q : ℝ × ℝ, K k q * (h - g) (p - q)) ^ 2 +
        ((∫ q : ℝ × ℝ, K k q * g (p - q)) - g p) ^ 2) volume := hI1.add hI2
    have hM := integral_mono hI0 ((hI12.add hI3).const_mul 3) hPt3
    simp only [Pi.add_apply] at hM
    rw [integral_const_mul, integral_add hI12 hI3, integral_add hI1 hI2] at hM
    exact hM.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hTerm1 hTerm2) hgDiffSq) (by norm_num))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith only [hSumLe, hε]

/-- Properties of the 2D product bump kernel `K(q) = α.normed volume q.1 * α.normed volume q.2`. -/
theorem prodBump_props (α : ContDiffBump (0 : ℝ)) :
    let a := α.normed volume
    let K : ℝ × ℝ → ℝ := fun q => a q.1 * a q.2
    Continuous K ∧ HasCompactSupport K ∧ (∀ q : ℝ × ℝ, 0 ≤ K q) ∧
      Integrable K volume ∧ (∫ q : ℝ × ℝ, K q) = 1 ∧
      (∀ q : ℝ × ℝ, α.rOut < ‖q‖ → K q = 0) := by
  intro a K
  have hCont : Continuous K :=
    ((α.continuous_normed (μ := volume)).comp continuous_fst).mul
      ((α.continuous_normed (μ := volume)).comp continuous_snd)
  have hSupp (q : ℝ × ℝ) (hq : α.rOut < ‖q‖) : K q = 0 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hq
    dsimp only [K]
    rcases hq with h1 | h2
    · have hN : q.1 ∉ tsupport a := by
        rw [α.tsupport_normed_eq (μ := volume), Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact not_le.mpr h1
      rw [image_eq_zero_of_notMem_tsupport hN, zero_mul]
    · have hN : q.2 ∉ tsupport a := by
        rw [α.tsupport_normed_eq (μ := volume), Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact not_le.mpr h2
      rw [image_eq_zero_of_notMem_tsupport hN, mul_zero]
  have hComp : HasCompactSupport K :=
    (isCompact_closedBall (0 : ℝ × ℝ) α.rOut).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun q hq => by
        by_contra hNot; apply Function.mem_support.mp hq
        refine hSupp q ?_
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hNot) Metric.isClosed_closedBall)
  have hNN (q : ℝ × ℝ) : 0 ≤ K q :=
    mul_nonneg (α.nonneg_normed (μ := volume) q.1) (α.nonneg_normed (μ := volume) q.2)
  have hInt : Integrable K volume := by
    rw [Measure.volume_eq_prod]
    exact (α.integrable_normed (μ := volume)).mul_prod (α.integrable_normed (μ := volume))
  have hInt1 : (∫ q : ℝ × ℝ, K q) = 1 := by
    have hProd : Integrable K (volume.prod volume) :=
      (α.integrable_normed (μ := volume)).mul_prod (α.integrable_normed (μ := volume))
    rw [Measure.volume_eq_prod, integral_prod _ hProd]
    dsimp only [K, a]
    simp_rw [integral_const_mul, α.integral_normed (μ := volume), mul_one]
    exact α.integral_normed (μ := volume)
  exact ⟨hCont, hComp, hNN, hInt, hInt1, hSupp⟩

/-- Chain rule for `r ↦ ∫ y in 0..f r, φ (r, y)` along any differentiable curve `f`. -/
private lemma hasDerivAt_integral_comp_curve {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ)
    {t z : ℝ} {f : ℝ → ℝ} {hf' : ℝ} (hfD : HasDerivAt f hf' t) (hft : f t = z) :
    HasDerivAt (fun r => ∫ y in (0 : ℝ)..f r, φ (r, y))
      ((∫ y in (0 : ℝ)..z, fderiv ℝ φ (t, y) (1, 0)) + φ (t, z) * hf') t := by
  let Φ_int (r w : ℝ) : ℝ := ∫ y in (0 : ℝ)..w, φ (r, y)
  let Φ_dt (r w : ℝ) : ℝ := ∫ y in (0 : ℝ)..w, fderiv ℝ φ (r, y) (1, 0)
  have hφDtCont : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨Bφt, hBφt⟩ := (hφComp.isCompact.image hφDtCont.norm).bddAbove
  have hφtBnd (p : ℝ × ℝ) : |fderiv ℝ φ p (1, 0)| ≤ max Bφt 0 := by
    by_cases hp : p ∈ tsupport φ
    · exact (hBφt ⟨p, hp, rfl⟩).trans (le_max_left _ 0)
    · have h0 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)
      simp [h0]
  have hPartialT (z₀ : ℝ) : HasDerivAt (fun r => Φ_int r z₀) (Φ_dt t z₀) t := by
    dsimp only [Φ_int, Φ_dt]
    have hD := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t)
      (F := fun r y => φ (r, y)) (F' := fun r y => fderiv ℝ φ (r, y) (1, 0))
      (bound := fun _ => max Bφt 0) (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun r => (hφ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 z₀)
      ((hφDtCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y _ r _ => by rw [Real.norm_eq_abs]; exact hφtBnd (r, y))
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun y _ r _ => ((hφ.differentiable (by simp) (r, y)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))))
    exact hD.2
  have hPartialZ (r₀ z₀ : ℝ) : HasDerivAt (fun w => Φ_int r₀ w) (φ (r₀, z₀)) z₀ :=
    intervalIntegral.integral_hasDerivAt_right ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 z₀)
      ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter volume (𝓝 z₀))
      ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)
  rw [hasDerivAt_iff_tendsto_slope]
  have hT1 : Tendsto (fun r => (r - t)⁻¹ * (Φ_int r z - Φ_int t z)) (𝓝[≠] t) (𝓝 (Φ_dt t z)) := by
    have hSlope : (fun r => (r - t)⁻¹ * (Φ_int r z - Φ_int t z)) =
        slope (fun r => Φ_int r z) t := by
      funext r
      rw [slope_def_field, div_eq_inv_mul]
    rw [hSlope]
    exact hasDerivAt_iff_tendsto_slope.mp (hPartialT z)
  have hT2 : Tendsto (fun r => (r - t)⁻¹ * (Φ_int r (f r) - Φ_int r z)) (𝓝[≠] t) (𝓝 (φ (t, z) * hf')) := by
    have hEqZ (r : ℝ) : Φ_int r (f r) - Φ_int r z = (f r - z) * ∫ θ in (0 : ℝ)..1, φ (r, z + θ * (f r - z)) := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun θ => Φ_int r (z + θ * (f r - z)))
        (f' := fun θ => (f r - z) * φ (r, z + θ * (f r - z)))
        (fun θ _ => by
          have hIn : HasDerivAt (fun u => z + u * (f r - z)) (f r - z) θ := by
            simpa using ((hasDerivAt_id θ).mul_const (f r - z)).const_add z
          simpa only [Function.comp_def, mul_comm] using!
            (hPartialZ r (z + θ * (f r - z))).comp θ hIn)
        ((continuous_const.mul (hφ.continuous.comp (continuous_const.prodMk
          (continuous_const.add (continuous_id.mul continuous_const))))).intervalIntegrable 0 1)
      simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hFTC
      rw [intervalIntegral.integral_const_mul] at hFTC
      exact hFTC.symm
    have hFSlope : Tendsto (fun r => (r - t)⁻¹ * (f r - z)) (𝓝[≠] t) (𝓝 hf') := by
      have hSlope : (fun r => (r - t)⁻¹ * (f r - z)) = slope f t := by
        funext r
        rw [slope_def_field, div_eq_inv_mul, hft]
      rw [hSlope]
      exact hasDerivAt_iff_tendsto_slope.mp hfD
    have hAvg : Tendsto (fun r => ∫ θ in (0 : ℝ)..1, φ (r, z + θ * (f r - z))) (𝓝[≠] t) (𝓝 (φ (t, z))) := by
      have hContUnc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (θ : ℝ) => φ (p.1, z + θ * (p.2 - z))) :=
        hφ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_const.add (continuous_snd.mul ((continuous_snd.comp continuous_fst).sub continuous_const))))
      have hC : Continuous (fun p : ℝ × ℝ => ∫ θ in (0 : ℝ)..1, φ (p.1, z + θ * (p.2 - z))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContUnc 0 1
      have hLim := (hC.continuousAt (x := (t, z))).tendsto.comp
        (tendsto_id.prodMk_nhds (by rw [← hft]; exact hfD.continuousAt.tendsto))
      have hAt : (∫ θ in (0 : ℝ)..1, φ (t, z + θ * (z - z))) = φ (t, z) := by simp
      rw [hAt] at hLim
      exact hLim.mono_left nhdsWithin_le_nhds
    have hMul := hAvg.mul hFSlope
    refine hMul.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [hEqZ r]; ring
  refine (hT1.add hT2).congr' (Eventually.of_forall fun r => ?_)
  dsimp only [Φ_int]; rw [slope_def_field, div_eq_inv_mul, hft]; ring

/-- Joint continuity of `(t, z) ↦ ∫ y in 0..z, F (t, y)` for continuous `F : ℝ × ℝ → ℝ`. -/
private lemma continuous_parametric_antideriv {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2, F (p.1, y)) := by
  have hEq : (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2, F (p.1, y)) =
      fun p : ℝ × ℝ => p.2 * ∫ θ in (0 : ℝ)..1, F (p.1, θ * p.2) := by
    funext ⟨t, z⟩
    have h1 := intervalIntegral.smul_integral_comp_mul_right (fun y => F (t, y)) (a := (0 : ℝ)) (b := 1) z
    simpa only [zero_mul, one_mul, smul_eq_mul] using h1.symm
  rw [hEq]
  have hContUnc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (θ : ℝ) => F (p.1, θ * p.2)) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.mul (continuous_snd.comp continuous_fst)))
  exact continuous_snd.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContUnc 0 1)

/-- Cauchy–Schwarz `L¹ ≤ √(vol) · L²` bound on a finite-measure measurable set. -/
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

set_option maxHeartbeats 3500000 in
/-- **Step 2b (Weak Time-Derivative of `G_inv` in Rank Coordinates)**:
For `v(p) := u_m (p.1, G_inv p)`, for EVERY `φ ∈ C^∞_c(Ioo 0 1 ×ˢ Ioo 0 M)`,
`∫ p : ℝ × ℝ, v p * φ p = -(∫ p : ℝ × ℝ, G_inv p * fderiv ℝ φ p (1, 0))`. -/
theorem weak_dt_invertedHeight_of_velocity {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {u_m : ℝ × ℝ → ℝ} (humMeas : Measurable u_m)
    (humMemLp : MemLp u_m 2 (regularLimitWeightedMeasure ν))
    (hVel : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ →
      (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
      (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) =
        ∫ p : ℝ × ℝ, u_m p * deriv (ψ p.1) p.2 ∂regularLimitWeightedMeasure ν)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφComp : HasCompactSupport φ)
    (hφSub : tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (L ^ (3 / 2 : ℝ))) :
    let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν (clampUnitTime p.1)) p.2
    let v : ℝ × ℝ → ℝ := fun p => u_m (p.1, G_inv p)
    (∫ p : ℝ × ℝ, v p * φ p) = -(∫ p : ℝ × ℝ, G_inv p * fderiv ℝ φ p (1, 0)) := by
  intro G_inv v
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  let ρ := regularLimitDensity ν
  let T (t x : ℝ) : ℝ := (ν (clampUnitTime t)).real (Ici x)
  let w (t x : ℝ) : ℝ := u_m (t, x) * ρ t x
  obtain ⟨R_s, hRsPos, hSuppν⟩ := hReg.compactSupport
  obtain ⟨hρMeas, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, hρUnifBnd, hρWD⟩ := regularLimitDensity_props hL hReg
  have hρMeas' : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (ρ p.1 p.2)) := hρMeas.ennreal_ofReal
  have hTailCont := continuousOn_tail_of_regularLimit hL hReg
  have hSliceCont (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Continuous (T t) :=
    continuous_tail_slice hTailCont ht
  have hSlice (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    invertedHeight_tail_iff_and_map hM0 hRsPos (hReg.total _) (hSuppν _) (hSliceCont t ht)
  obtain ⟨hGMeas, hΦMeas, hMapEq⟩ := measurePreserving_invertedHeight hL hReg
  have hTailMeas (s : ℝ) : Measurable (T s) := by
    haveI : IsFiniteMeasure (ν (clampUnitTime s)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    exact (show Antitone (T s) from fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)).measurable
  have hTailLeM (s x : ℝ) : T s x ≤ M := by
    haveI : IsFiniteMeasure (ν (clampUnitTime s)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    exact (measureReal_mono (subset_univ _)).trans_eq
      (by rw [measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le])
  by_cases hEmp : (tsupport φ).Nonempty
  · -- Choose temporal margin `δ_t ∈ (0, 1/4)` so `tsupport φ ⊆ Ioo (2 δ_t) (1 - 2 δ_t) ×ˢ Ioo 0 M`
    have hFstComp : IsCompact (Prod.fst '' tsupport φ) := hφComp.isCompact.image continuous_fst
    have hFstNe : (Prod.fst '' tsupport φ).Nonempty := hEmp.image Prod.fst
    obtain ⟨t_min, htMinMem, htMinLe⟩ := hFstComp.exists_isMinOn hFstNe continuousOn_id
    obtain ⟨t_max, htMaxMem, htMaxGe⟩ := hFstComp.exists_isMaxOn hFstNe continuousOn_id
    have htMin0 : 0 < t_min := by rcases htMinMem with ⟨p, hp, rfl⟩; exact (hφSub hp).1.1
    have htMax1 : t_max < 1 := by rcases htMaxMem with ⟨p, hp, rfl⟩; exact (hφSub hp).1.2
    let δ_t : ℝ := min t_min (1 - t_max) / 4
    have hδtPos : 0 < δ_t := div_pos (lt_min htMin0 (sub_pos.mpr htMax1)) (by norm_num)
    have hδtLt : δ_t < 1 / 4 := by
      have hMinLe : min t_min (1 - t_max) ≤ 1 / 2 := by
        by_cases h : t_min ≤ 1 / 2
        · exact (min_le_left _ _).trans h
        · have hLe : t_min ≤ t_max := htMinLe htMaxMem
          exact (min_le_right _ _).trans (by linarith)
      dsimp only [δ_t]; linarith
    have hφTimeSub (p : ℝ × ℝ) (hp : p ∈ tsupport φ) : p.1 ∈ Ioo (2 * δ_t) (1 - 2 * δ_t) := by
      have h1 : t_min ≤ p.1 := htMinLe ⟨p, hp, rfl⟩
      have h2 : p.1 ≤ t_max := htMaxGe ⟨p, hp, rfl⟩
      have hMin1 : 4 * δ_t ≤ t_min := by dsimp only [δ_t]; linarith [min_le_left t_min (1 - t_max)]
      have hMin2 : 4 * δ_t ≤ 1 - t_max := by dsimp only [δ_t]; linarith [min_le_right t_min (1 - t_max)]
      exact ⟨by linarith, by linarith⟩
    -- Boxes `B_tx ⊆ B_pad ⊆ Ioo 0 1 ×ˢ univ`
    let R_box : ℝ := R_s + 2
    have hRboxPos : 0 < R_box := by dsimp only [R_box]; positivity
    let B_tx : Set (ℝ × ℝ) := Icc δ_t (1 - δ_t) ×ˢ Icc (-R_box) R_box
    let B_pad : Set (ℝ × ℝ) := Icc (δ_t / 2) (1 - δ_t / 2) ×ˢ Icc (-(R_box + 1)) (R_box + 1)
    have hBtxComp : IsCompact B_tx := isCompact_Icc.prod isCompact_Icc
    have hBpadComp : IsCompact B_pad := isCompact_Icc.prod isCompact_Icc
    have hBpadIn : B_pad ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun p hp =>
      ⟨⟨by linarith only [hp.1.1, hδtPos], by linarith only [hp.1.2, hδtPos]⟩, mem_univ _⟩
    have hBtxSubPad : B_tx ⊆ B_pad := Set.prod_mono
      (fun t ht => ⟨by linarith only [ht.1, hδtPos], by linarith only [ht.2, hδtPos]⟩)
      (fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
    -- `T₀, w₀ ∈ L²(volume)` supported on `B_pad`
    let T₀ : ℝ × ℝ → ℝ := B_pad.indicator (Function.uncurry T)
    let w₀ : ℝ × ℝ → ℝ := B_pad.indicator (Function.uncurry w)
    have hT₀Lp : MemLp T₀ 2 volume := by
      have hTM : AEStronglyMeasurable (Function.uncurry T) (volume.restrict B_pad) :=
        (hTailCont.mono hBpadIn).aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      have hT₀M : AEStronglyMeasurable T₀ volume :=
        (aestronglyMeasurable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr hTM
      haveI : IsFiniteMeasure (volume.restrict B_pad) := ⟨by rw [Measure.restrict_apply_univ]; exact hBpadComp.measure_lt_top⟩
      have hDomLp : MemLp (B_pad.indicator fun _ : ℝ × ℝ => M) 2 volume :=
        (memLp_indicator_iff_restrict (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet).mpr
          (MemLp.of_bound aestronglyMeasurable_const M (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs, abs_of_pos hM0]))
      refine hDomLp.mono' hT₀M (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ B_pad
      · dsimp only [T₀]; rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Real.norm_eq_abs]
        dsimp only [Function.uncurry, T]
        rw [abs_of_nonneg measureReal_nonneg]; exact hTailLeM p.1 p.2
      · dsimp only [T₀]; rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, norm_zero]
    obtain ⟨C_ρ, hCρPos, hCρBnd⟩ := hρUnifBnd (δ_t / 2) ⟨half_pos hδtPos, by linarith only [hδtLt]⟩
    have hw₀Lp : MemLp w₀ 2 volume := by
      have hMeas : Measurable w₀ := (humMeas.mul hρMeas).indicator (measurableSet_Icc.prod measurableSet_Icc)
      refine (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr ?_
      have huSqInt : Integrable (fun p : ℝ × ℝ => (u_m p) ^ 2 * ρ p.1 p.2)
          (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
        have h1 := (integrable_withDensity_iff hρMeas'
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp humMemLp.integrable_sq
        refine h1.congr (Eventually.of_forall fun p => ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (hρNN p.1 p.2)]
      have hDom : Integrable (B_pad.indicator fun p : ℝ × ℝ => C_ρ * ((u_m p) ^ 2 * ρ p.1 p.2)) volume :=
        (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
          ((huSqInt.const_mul C_ρ).mono_measure (Measure.restrict_mono hBpadIn le_rfl))
      refine hDom.mono' (hMeas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hp : p ∈ B_pad
      · rw [Set.indicator_of_mem hp]; dsimp only [w₀]; rw [Set.indicator_of_mem hp]
        change (u_m p * ρ p.1 p.2) ^ 2 ≤ C_ρ * ((u_m p) ^ 2 * ρ p.1 p.2)
        have hLe : ρ p.1 p.2 ≤ C_ρ := hCρBnd p.1 hp.1 p.2
        have hNN : 0 ≤ (u_m p) ^ 2 * ρ p.1 p.2 := mul_nonneg (sq_nonneg _) (hρNN p.1 p.2)
        calc (u_m p * ρ p.1 p.2) ^ 2 = ρ p.1 p.2 * ((u_m p) ^ 2 * ρ p.1 p.2) := by ring
          _ ≤ C_ρ * ((u_m p) ^ 2 * ρ p.1 p.2) := mul_le_mul_of_nonneg_right hLe hNN
      · rw [Set.indicator_of_notMem hp]; dsimp only [w₀]; rw [Set.indicator_of_notMem hp, zero_pow two_ne_zero]
    -- Product 1D mollifiers `α_k` of radius `< r_m = min (δ_t / 4) (1 / 2)`
    let r_m : ℝ := min (δ_t / 4) (1 / 2)
    have hrmPos : 0 < r_m := lt_min (by positivity) (by norm_num)
    let α_k (k : ℕ) : ContDiffBump (0 : ℝ) :=
      ⟨r_m / (2 * ((k + 2 : ℕ) : ℝ)), r_m / ((k + 2 : ℕ) : ℝ), by positivity,
        by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hrmPos, (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]⟩
    have hαRad (k : ℕ) : (α_k k).rOut < r_m := by
      change r_m / ((k + 2 : ℕ) : ℝ) < r_m
      exact div_lt_self hrmPos (by exact_mod_cast (by omega : 1 < k + 2))
    have hαTend0 : Tendsto (fun k => (α_k k).rOut) atTop (𝓝 0) := by
      change Tendsto (fun k : ℕ => r_m / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0)
      exact (tendsto_const_div_atTop_nhds_zero_nat r_m).comp (tendsto_add_atTop_nat 2)
    let a_k (k : ℕ) : ℝ → ℝ := (α_k k).normed volume
    let K_k (k : ℕ) (q : ℝ × ℝ) : ℝ := a_k k q.1 * a_k k q.2
    have hKProps (k : ℕ) := prodBump_props (α_k k)
    -- Define BOTH `T_k` and `w_k` directly as 2D convolutions with `K_k k`!
    let T_k (k : ℕ) (t x : ℝ) : ℝ := ∫ q : ℝ × ℝ, K_k k q * T₀ ((t, x) - q)
    let w_k (k : ℕ) (t x : ℝ) : ℝ := ∫ q : ℝ × ℝ, K_k k q * w₀ ((t, x) - q)
    have hTkCont (k : ℕ) : Continuous (fun p : ℝ × ℝ => T_k k p.1 p.2) :=
      (hKProps k).2.1.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hKProps k).1 (hT₀Lp.locallyIntegrable one_le_two)
    have hwkCont (k : ℕ) : Continuous (fun p : ℝ × ℝ => w_k k p.1 p.2) :=
      (hKProps k).2.1.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hKProps k).1 (hw₀Lp.locallyIntegrable one_le_two)
    have haSupp (k : ℕ) (u : ℝ) (hu : (α_k k).rOut < |u|) : a_k k u = 0 :=
      image_eq_zero_of_notMem_tsupport fun hMem => by
        rw [(α_k k).tsupport_normed_eq (μ := volume), Metric.mem_closedBall, Real.dist_eq, sub_zero] at hMem
        linarith only [hMem, hu]
    -- Iterated-integral identity for any `F₀ = B_pad.indicator (Function.uncurry F) ∈ L²`
    have hConvIter (k : ℕ) {F : ℝ → ℝ → ℝ} (hF₀Lp : MemLp (B_pad.indicator (Function.uncurry F)) 2 volume)
        {t x : ℝ} (ht : t ∈ Icc (3 * δ_t / 4) (1 - 3 * δ_t / 4)) (hx : x ∈ Icc (-R_box) R_box) :
        (∫ q : ℝ × ℝ, K_k k q * B_pad.indicator (Function.uncurry F) ((t, x) - q)) =
          ∫ s in Ioc (δ_t / 2) (1 - δ_t / 2), a_k k (t - s) * ∫ y : ℝ, a_k k (x - y) * F s y := by
      let F₀ := B_pad.indicator (Function.uncurry F)
      rw [← MeasureTheory.integral_sub_left_eq_self (fun q : ℝ × ℝ => K_k k q * F₀ ((t, x) - q)) volume (t, x)]
      simp only [sub_sub_cancel]
      have hKShiftC : Continuous (fun q : ℝ × ℝ => a_k k (t - q.1) * a_k k (x - q.2)) :=
        (((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
          (((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))
      have hKShiftComp : HasCompactSupport (fun q : ℝ × ℝ => a_k k (t - q.1) * a_k k (x - q.2)) :=
        (isCompact_closedBall (t, x) (α_k k).rOut).of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun q hq => by
            by_contra hNot; apply Function.mem_support.mp hq
            rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, not_le, lt_max_iff] at hNot
            rcases hNot with h1 | h2
            · rw [abs_sub_comm] at h1; rw [haSupp k (t - q.1) h1, zero_mul]
            · rw [abs_sub_comm] at h2; rw [haSupp k (x - q.2) h2, mul_zero]) Metric.isClosed_closedBall)
      have hIntP : Integrable (fun q : ℝ × ℝ => (a_k k (t - q.1) * a_k k (x - q.2)) * F₀ q) (volume.prod volume) := by
        have hKLp : MemLp (fun q : ℝ × ℝ => a_k k (t - q.1) * a_k k (x - q.2)) 2 volume :=
          hKShiftC.memLp_of_hasCompactSupport hKShiftComp
        have h1 := hKLp.integrable_mul hF₀Lp
        rwa [Measure.volume_eq_prod] at h1
      have hRewrite : (∫ q : ℝ × ℝ, K_k k ((t, x) - q) * F₀ q) =
          ∫ q : ℝ × ℝ, (a_k k (t - q.1) * a_k k (x - q.2)) * F₀ q := rfl
      rw [hRewrite, Measure.volume_eq_prod, integral_prod _ hIntP]
      symm
      have hOutS (s : ℝ) (hs : s ∉ Ioc (δ_t / 2) (1 - δ_t / 2)) : a_k k (t - s) = 0 := by
        refine haSupp k (t - s) ?_
        have h1 : (α_k k).rOut < δ_t / 4 := (hαRad k).trans_le (min_le_left _ _)
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hs; rw [lt_abs]
        rcases hs with h | h; exact Or.inl (by linarith only [ht.1, h, h1]); exact Or.inr (by linarith only [ht.2, h, h1])
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by rw [hOutS s hs, zero_mul])]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      by_cases hsIn : s ∈ Icc (δ_t / 2) (1 - δ_t / 2)
      · rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only [F₀]
        by_cases hy : y ∈ Icc (-(R_box + 1)) (R_box + 1)
        · rw [Set.indicator_of_mem (show (s, y) ∈ B_pad from ⟨hsIn, hy⟩)]; dsimp only [Function.uncurry]; ring
        · have hOutY : (α_k k).rOut < |x - y| := by
            have h1 : (α_k k).rOut < 1 / 2 := (hαRad k).trans_le (min_le_right _ _)
            rw [mem_Icc, not_and_or, not_le, not_le] at hy; rw [lt_abs]
            rcases hy with h | h; exact Or.inl (by linarith only [hx.1, h, h1]); exact Or.inr (by linarith only [hx.2, h, h1])
          have hNot : (s, y) ∉ B_pad := fun h => hy h.2
          rw [haSupp k (x - y) hOutY, Set.indicator_of_notMem hNot]; ring
      · have hOutS' : a_k k (t - s) = 0 := by
          refine haSupp k (t - s) ?_
          have h1 : (α_k k).rOut < δ_t / 4 := (hαRad k).trans_le (min_le_left _ _)
          rw [mem_Icc, not_and_or, not_le, not_le] at hsIn; rw [lt_abs]
          rcases hsIn with h | h; exact Or.inl (by linarith only [ht.1, h, h1]); exact Or.inr (by linarith only [ht.2, h, h1])
        simp [hOutS']
    -- Smooth antiderivative `Φ_int`, `Φ_dt` and bounds
    let Φ_int (t z : ℝ) : ℝ := ∫ y in (0 : ℝ)..z, φ (t, y)
    let Φ_dt (t z : ℝ) : ℝ := ∫ y in (0 : ℝ)..z, fderiv ℝ φ (t, y) (1, 0)
    have hφDtCont : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hΦdtCont : Continuous (Function.uncurry Φ_dt) := continuous_parametric_antideriv hφDtCont
    obtain ⟨Bφ0, hBφ0⟩ := (hφComp.isCompact.image hφ.continuous.norm).bddAbove
    obtain ⟨Bφt, hBφt⟩ := (hφComp.isCompact.image hφDtCont.norm).bddAbove
    have hφBnd (p : ℝ × ℝ) : |φ p| ≤ max Bφ0 0 := by
      by_cases hp : p ∈ tsupport φ
      · exact (hBφ0 ⟨p, hp, rfl⟩).trans (le_max_left _ 0)
      · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact le_max_right _ 0
    have hφtBnd (p : ℝ × ℝ) : |fderiv ℝ φ p (1, 0)| ≤ max Bφt 0 := by
      by_cases hp : p ∈ tsupport φ
      · exact (hBφt ⟨p, hp, rfl⟩).trans (le_max_left _ 0)
      · have h0 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)
        simp [h0]
    -- Show `HasDerivAt (fun r => T_k k r x) (w_k k t x) t` everywhere on `B_tx`!
    have hTkDeriv (k : ℕ) (t : ℝ) (ht : t ∈ Icc δ_t (1 - δ_t)) (x : ℝ) (hx : x ∈ Icc (-R_box) R_box) :
        HasDerivAt (fun r => T_k k r x) (w_k k t x) t := by
      have haCD : ContDiff ℝ (⊤ : ℕ∞) (a_k k) := (α_k k).contDiff_normed
      let g_x (s : ℝ) : ℝ := ∫ y : ℝ, a_k k (x - y) * T s y
      have hInnerC : ContinuousOn g_x (Icc (δ_t / 2) (1 - δ_t / 2)) := by
        have hEq (s : ℝ) : g_x s = ∫ y in Icc (-(R_box + 1)) (R_box + 1), a_k k (x - y) * T s y :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
            have h1 : (α_k k).rOut < 1 / 2 := (hαRad k).trans_le (min_le_right _ _)
            have hOut : (α_k k).rOut < |x - y| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hy; rw [lt_abs]
              rcases hy with h | h; exact Or.inl (by linarith only [hx.1, h, h1]); exact Or.inr (by linarith only [hx.2, h, h1])
            rw [haSupp k (x - y) hOut, zero_mul]).symm
        intro s₀ hs₀
        have hEq' : g_x = fun s => ∫ y in Icc (-(R_box + 1)) (R_box + 1), a_k k (x - y) * T s y := funext hEq
        rw [hEq']
        obtain ⟨Ma, hMa⟩ := (((α_k k).hasCompactSupport_normed (μ := volume)).isCompact.image
          ((α_k k).continuous_normed (μ := volume)).norm).bddAbove
        refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => max Ma 0 * M) ?_ ?_
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
        · exact Eventually.of_forall fun s =>
            (((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              (hTailMeas s).aestronglyMeasurable
        · refine Eventually.of_forall fun s => Eventually.of_forall fun y => ?_
          have hTa : |a_k k (x - y)| ≤ max Ma 0 := by
            by_cases hm : x - y ∈ tsupport (a_k k)
            · exact (hMa ⟨x - y, hm, rfl⟩).trans (le_max_left _ 0)
            · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right _ 0
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul hTa (hTailLeM s y) measureReal_nonneg (le_max_right _ 0)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
          have hTAt : ContinuousWithinAt (fun s => T s y) (Icc (δ_t / 2) (1 - δ_t / 2)) s₀ :=
            (hTailCont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => by
              change s ∈ Ioo (0 : ℝ) 1 ∧ y ∈ univ
              exact ⟨⟨by linarith only [hs.1, hδtPos], by linarith only [hs.2, hδtPos]⟩, mem_univ y⟩) s₀ hs₀
          exact continuousWithinAt_const.mul hTAt
      have hg_xBnd (s : ℝ) : |g_x s| ≤ M := by
        have hIntG : Integrable (fun y : ℝ => a_k k (x - y) * T s y) volume :=
          ((((α_k k).integrable_normed (μ := volume)).comp_sub_left x).const_mul M).mono'
            ((((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              (hTailMeas s).aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((α_k k).nonneg_normed (μ := volume) _),
                abs_of_nonneg measureReal_nonneg, mul_comm]
              exact mul_le_mul_of_nonneg_right (hTailLeM s y) ((α_k k).nonneg_normed (μ := volume) _))
        calc |g_x s| = ‖∫ y : ℝ, a_k k (x - y) * T s y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ y : ℝ, ‖a_k k (x - y) * T s y‖ := MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ y : ℝ, M * a_k k (x - y) := integral_mono hIntG.norm
              ((((α_k k).integrable_normed (μ := volume)).comp_sub_left x).const_mul M) fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((α_k k).nonneg_normed (μ := volume) _),
                  abs_of_nonneg measureReal_nonneg, mul_comm]
                exact mul_le_mul_of_nonneg_right (hTailLeM s y) ((α_k k).nonneg_normed (μ := volume) _)
          _ = M := by rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self (a_k k) volume x,
              (α_k k).integral_normed (μ := volume), mul_one]
      have hDerivRaw : HasDerivAt (fun r => T_k k r x) (∫ s in Ioc (δ_t / 2) (1 - δ_t / 2), deriv (a_k k) (t - s) * g_x s) t := by
        have hEqOn : ∀ᶠ r in 𝓝 t, T_k k r x = ∫ s in Ioc (δ_t / 2) (1 - δ_t / 2), a_k k (r - s) * g_x s := by
          filter_upwards [Metric.ball_mem_nhds t (show 0 < δ_t / 4 by positivity)] with r hr
          have hrDist : |r - t| < δ_t / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hr
          have hrIn : r ∈ Icc (3 * δ_t / 4) (1 - 3 * δ_t / 4) := by
            have := abs_lt.mp hrDist; exact ⟨by linarith only [this.1, ht.1], by linarith only [this.2, ht.2]⟩
          exact hConvIter k hT₀Lp hrIn hx
        refine HasDerivAt.congr_of_eventuallyEq ?_ hEqOn
        obtain ⟨Md, hMd⟩ := (((α_k k).hasCompactSupport_normed (μ := volume)).deriv.isCompact.image
          (haCD.continuous_deriv (by simp)).norm).bddAbove
        have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (δ_t / 2) (1 - δ_t / 2)))
          (F := fun r s => a_k k (r - s) * g_x s) (F' := fun r s => deriv (a_k k) (r - s) * g_x s)
          (x₀ := t) (bound := fun _ => max Md 0 * M)
          (Metric.ball_mem_nhds t (show 0 < δ_t / 4 by positivity)) ?_ ?_ ?_ ?_
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        · exact hD.2
        · exact Eventually.of_forall fun r =>
            ((((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)).continuousOn.mul
              (hInnerC.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
        · exact (((((α_k k).continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)).continuousOn.mul
            hInnerC).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        · exact ((((haCD.continuous_deriv (by simp)).comp (continuous_const.sub continuous_id)).continuousOn.mul
            (hInnerC.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
        · refine Eventually.of_forall fun s r _ => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |deriv (a_k k) (r - s)| ≤ max Md 0 := by
            by_cases hm : r - s ∈ tsupport (deriv (a_k k))
            · exact (hMd ⟨r - s, hm, rfl⟩).trans (le_max_left _ 0)
            · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right _ 0
          exact mul_le_mul h1 (hg_xBnd s) (abs_nonneg _) (le_max_right _ 0)
        · refine Eventually.of_forall fun s r _ => ?_
          have hSub : HasDerivAt (fun u => u - s) 1 r := by simpa using (hasDerivAt_id r).sub_const s
          simpa only [Function.comp_def, mul_one] using!
            ((haCD.differentiable (by simp) (r - s)).hasDerivAt.comp r hSub).mul_const (g_x s)
      have hIdent : (∫ s in Ioc (δ_t / 2) (1 - δ_t / 2), deriv (a_k k) (t - s) * g_x s) = w_k k t x := by
        let θ : ℝ → ℝ := fun s => a_k k (t - s)
        let ζ : ℝ → ℝ := fun y => a_k k (x - y)
        have hθCD : ContDiff ℝ (⊤ : ℕ∞) θ := haCD.comp (contDiff_const.sub contDiff_id)
        have hζCD : ContDiff ℝ (⊤ : ℕ∞) ζ := haCD.comp (contDiff_const.sub contDiff_id)
        have hθSupp : tsupport θ ⊆ Ioo (0 : ℝ) 1 := by
          refine (closure_minimal (fun s hs => ?_) (isClosed_Icc (a := δ_t / 2) (b := 1 - δ_t / 2))).trans
            fun s hs => ⟨by linarith only [hs.1, hδtPos], by linarith only [hs.2, hδtPos]⟩
          by_contra hNot
          apply Function.mem_support.mp hs; dsimp only [θ]
          refine haSupp k (t - s) ?_
          have h1 : (α_k k).rOut < δ_t / 4 := (hαRad k).trans_le (min_le_left _ _)
          rw [mem_Icc, not_and_or, not_le, not_le] at hNot; rw [lt_abs]
          rcases hNot with h | h
          · exact Or.inl (by linarith only [ht.1, h, h1, hδtPos])
          · exact Or.inr (by linarith only [ht.2, h, h1, hδtPos])
        have hθComp : HasCompactSupport θ :=
          (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset (isClosed_tsupport _) (hθSupp.trans Ioo_subset_Icc_self)
        have hζComp : HasCompactSupport ζ :=
          (isCompact_closedBall x (α_k k).rOut).of_isClosed_subset (isClosed_tsupport _)
            (closure_minimal (fun y hy => by
              by_contra hNot; apply Function.mem_support.mp hy; dsimp only [ζ]
              refine haSupp k (x - y) ?_
              simpa only [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm y x, not_le] using hNot) Metric.isClosed_closedBall)
        have hSep := weak_dt_tail_separable hL hReg humMeas humMemLp hVel hθCD hθComp hθSupp hζCD hζComp
        have hθDeriv (s : ℝ) : deriv θ s = -deriv (a_k k) (t - s) := by
          have h1 : HasDerivAt (fun u => t - u) (-1) s := by
            simpa only [Pi.sub_def, id_eq, zero_sub] using! (hasDerivAt_const s t).sub (hasDerivAt_id s)
          have h2 := ((haCD.differentiable (by simp) (t - s)).hasDerivAt.comp s h1).deriv
          dsimp only [θ]; change deriv (a_k k ∘ HSub.hSub t) s = _; linarith only [h2]
        have hSubIoc : Ioc (δ_t / 2) (1 - δ_t / 2) ⊆ Ioc (0 : ℝ) 1 := fun s hs =>
          ⟨by linarith only [hs.1, hδtPos], by linarith only [hs.2, hδtPos]⟩
        have hDerivOut (s : ℝ) (hs : s ∉ Ioc (δ_t / 2) (1 - δ_t / 2)) : deriv (a_k k) (t - s) = 0 := by
          have h0 : fderiv ℝ (a_k k) (t - s) = 0 := image_eq_zero_of_notMem_tsupport fun hMem => by
            have h1 := tsupport_fderiv_subset ℝ hMem
            rw [(α_k k).tsupport_normed_eq (μ := volume), Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
            have h2 : (α_k k).rOut < δ_t / 4 := (hαRad k).trans_le (min_le_left _ _)
            have h3 := abs_le.mp h1
            rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
            rcases hs with h | h <;> linarith only [h, h2, h3.1, h3.2, ht.1, ht.2, hδtPos]
          rw [← fderiv_apply_one_eq_deriv, h0]; rfl
        have hLHS_eq : (∫ s in Ioc (δ_t / 2) (1 - δ_t / 2), deriv (a_k k) (t - s) * g_x s) =
            -(∫ s in (0 : ℝ)..1, deriv θ s * (∫ y : ℝ, T s y * ζ y)) := by
          rw [← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc hSubIoc
            (fun s hs => by rw [hDerivOut s hs.2, zero_mul]),
            ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [hθDeriv s]; dsimp only [g_x, ζ]
          have hComm : (∫ y : ℝ, a_k k (x - y) * T s y) = ∫ y : ℝ, T s y * a_k k (x - y) :=
            integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
          rw [hComm]; ring
        rw [hLHS_eq, ← hSep]
        dsimp only [w_k, w₀]
        rw [hConvIter k hw₀Lp ⟨by linarith only [ht.1, hδtPos], by linarith only [ht.2, hδtPos]⟩ hx,
          intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc hSubIoc (fun s hs => ?_) |>.trans ?_
        · have hOutS : a_k k (t - s) = 0 := by
            refine haSupp k (t - s) ?_
            have h1 : (α_k k).rOut < δ_t / 4 := (hαRad k).trans_le (min_le_left _ _)
            have hN := hs.2; rw [mem_Ioc, not_and_or, not_lt, not_le] at hN; rw [lt_abs]
            rcases hN with h | h
            · exact Or.inl (by linarith only [ht.1, h, h1, hδtPos])
            · exact Or.inr (by linarith only [ht.2, h, h1, hδtPos])
          dsimp only [θ]; rw [hOutS, zero_mul]
        · refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
          dsimp only [θ, ζ]; congr 1
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only [w, ρ]; ring
      rwa [hIdent] at hDerivRaw
    -- Smooth 1D FTC on `B_tx`: `∫_{B_tx} (Φ_dt(t, T_k) + φ(t, T_k) * w_k) = 0` for every `k`!
    have hEqZeroK (k : ℕ) : (∫ p in B_tx, (Φ_dt p.1 (T_k k p.1 p.2) + φ (p.1, T_k k p.1 p.2) * w_k k p.1 p.2)) = 0 := by
      have hIntegrandC : Continuous (fun p : ℝ × ℝ => Φ_dt p.1 (T_k k p.1 p.2) + φ (p.1, T_k k p.1 p.2) * w_k k p.1 p.2) :=
        (hΦdtCont.comp (continuous_fst.prodMk (hTkCont k))).add
          ((hφ.continuous.comp (continuous_fst.prodMk (hTkCont k))).mul (hwkCont k))
      have hIntB : Integrable (fun p : ℝ × ℝ => Φ_dt p.1 (T_k k p.1 p.2) + φ (p.1, T_k k p.1 p.2) * w_k k p.1 p.2)
          ((volume.restrict (Icc δ_t (1 - δ_t))).prod (volume.restrict (Icc (-R_box) R_box))) := by
        have h1 := hIntegrandC.continuousOn.integrableOn_compact (μ := volume) hBtxComp
        unfold IntegrableOn at h1; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
      rw [show B_tx = Icc δ_t (1 - δ_t) ×ˢ Icc (-R_box) R_box from rfl, Measure.volume_eq_prod,
        ← Measure.prod_restrict, integral_prod_symm _ hIntB]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith only [hδtLt])]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := δ_t) (b := 1 - δ_t)
        (f := fun t => Φ_int t (T_k k t x))
        (f' := fun t => Φ_dt t (T_k k t x) + φ (t, T_k k t x) * w_k k t x)
        (fun t ht => by
          rw [Set.uIcc_of_le (by linarith only [hδtLt])] at ht
          exact hasDerivAt_integral_comp_curve hφ hφComp (hTkDeriv k t ht x hx) rfl)
        ((hIntegrandC.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      rw [hFTC]
      have hEnd1 : Φ_int (1 - δ_t) (T_k k (1 - δ_t) x) = 0 := by
        dsimp only [Φ_int]
        have h0 (y : ℝ) : φ (1 - δ_t, y) = 0 := image_eq_zero_of_notMem_tsupport fun hMem => by
          have := (hφTimeSub (1 - δ_t, y) hMem).2; linarith only [this, hδtPos]
        simp [h0]
      have hEnd0 : Φ_int δ_t (T_k k δ_t x) = 0 := by
        dsimp only [Φ_int]
        have h0 (y : ℝ) : φ (δ_t, y) = 0 := image_eq_zero_of_notMem_tsupport fun hMem => by
          have := (hφTimeSub (δ_t, y) hMem).1; linarith only [this, hδtPos]
        simp [h0]
      rw [hEnd1, hEnd0, sub_self]
    -- Uniform convergence `T_k k → T` on `B_tx` in 25 lines directly from `T_k = K_k * T₀`!
    have hTkUnif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ B_tx, |T_k k p.1 p.2 - T p.1 p.2| ≤ ε := by
      intro ε hε
      have hUC := Metric.uniformContinuousOn_iff.mp (hBpadComp.uniformContinuousOn_of_continuous (hTailCont.mono hBpadIn))
      obtain ⟨η, hηPos, hη⟩ := hUC ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hαTend0 η hηPos
      refine ⟨N, fun k hk p hp => ?_⟩
      have hrLt : (α_k k).rOut < η := by
        have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (α_k k).rOut_pos] at this
      obtain ⟨hKC, hKComp, hKNN, hKInt, hKInt1, hKSupp⟩ := hKProps k
      have hInt1 : Integrable (fun q : ℝ × ℝ => K_k k q * T₀ (p - q)) volume :=
        hKComp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hKC (hT₀Lp.locallyIntegrable one_le_two) p
      have hInt2 : Integrable (fun q : ℝ × ℝ => K_k k q * T p.1 p.2) volume := hKInt.mul_const _
      have hSub : T_k k p.1 p.2 - T p.1 p.2 = ∫ q : ℝ × ℝ, K_k k q * (T₀ (p - q) - T p.1 p.2) := by
        have h1 := integral_sub hInt1 hInt2
        rw [integral_mul_const, hKInt1, one_mul] at h1
        change (∫ q : ℝ × ℝ, K_k k q * T₀ (p - q)) - T p.1 p.2 = _
        rw [← h1]; exact integral_congr_ae (Eventually.of_forall fun q => by dsimp only; ring)
      rw [hSub, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hIntDiff : Integrable (fun q : ℝ × ℝ => K_k k q * (T₀ (p - q) - T p.1 p.2)) volume :=
        (hInt1.sub hInt2).congr (Eventually.of_forall fun q => by dsimp only [Pi.sub_apply]; ring)
      calc (∫ q : ℝ × ℝ, ‖K_k k q * (T₀ (p - q) - T p.1 p.2)‖)
          ≤ ∫ q : ℝ × ℝ, K_k k q * ε := integral_mono hIntDiff.norm (hKInt.mul_const ε) fun q => by
            by_cases hq : ‖q‖ ≤ (α_k k).rOut
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKNN q)]
              refine mul_le_mul_of_nonneg_left ?_ (hKNN q)
              have hq1 : |q.1| ≤ (α_k k).rOut := (le_max_left _ _).trans hq
              have hq2 : |q.2| ≤ (α_k k).rOut := (le_max_right _ _).trans hq
              have hr1 : (α_k k).rOut < δ_t / 4 := (hαRad k).trans_le (min_le_left _ _)
              have hr2 : (α_k k).rOut < 1 / 2 := (hαRad k).trans_le (min_le_right _ _)
              have hpqPad : p - q ∈ B_pad := by
                change p.1 - q.1 ∈ Icc (δ_t / 2) (1 - δ_t / 2) ∧ p.2 - q.2 ∈ Icc (-(R_box + 1)) (R_box + 1)
                exact ⟨⟨by linarith only [(abs_le.mp hq1).2, hp.1.1, hr1, hδtPos],
                    by linarith only [(abs_le.mp hq1).1, hp.1.2, hr1, hδtPos]⟩,
                  ⟨by linarith only [(abs_le.mp hq2).2, hp.2.1, hr2],
                    by linarith only [(abs_le.mp hq2).1, hp.2.2, hr2]⟩⟩
              dsimp only [T₀]; rw [Set.indicator_of_mem hpqPad]
              have hDist : dist (p - q) p < η := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hq.trans_lt hrLt
              have hCl := hη (p - q) hpqPad p (hBtxSubPad hp) hDist
              rw [Real.dist_eq] at hCl; exact hCl.le
            · have hK0 := hKSupp q (lt_of_not_ge hq); dsimp only at hK0
              dsimp only [K_k, a_k]; rw [hK0, zero_mul, norm_zero, zero_mul]
        _ = ε := by rw [integral_mul_const, hKInt1, one_mul]
    -- Pass `k → ∞` in `hEqZeroK k` using `hTkUnif` and `sepMollify_L2_tendsto`!
    have hLimZero : (∫ p in B_tx, (Φ_dt p.1 (T p.1 p.2) + φ (p.1, T p.1 p.2) * w p.1 p.2)) = 0 := by
      have hwL2 := sepMollify_L2_tendsto hαTend0 hαTend0 hw₀Lp
      have hTend : Tendsto (fun k => ∫ p in B_tx, (Φ_dt p.1 (T_k k p.1 p.2) + φ (p.1, T_k k p.1 p.2) * w_k k p.1 p.2))
          atTop (𝓝 (∫ p in B_tx, (Φ_dt p.1 (T p.1 p.2) + φ (p.1, T p.1 p.2) * w p.1 p.2))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let K_z : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1) (M + 1)
        have hKzComp : IsCompact K_z := isCompact_Icc.prod isCompact_Icc
        have hVolB : 0 ≤ volume.real B_tx := measureReal_nonneg
        haveI : IsFiniteMeasure (volume.restrict B_tx) := ⟨by rw [Measure.restrict_apply_univ]; exact hBtxComp.measure_lt_top⟩
        have hW0Int : IntegrableOn w₀ B_tx := (hw₀Lp.mono_measure Measure.restrict_le_self).integrable one_le_two
        have hWInt : IntegrableOn (Function.uncurry w) B_tx :=
          hW0Int.congr_fun (fun p hp => Set.indicator_of_mem (hBtxSubPad hp) _) (measurableSet_Icc.prod measurableSet_Icc)
        let C_wL1 : ℝ := ∫ p in B_tx, |w p.1 p.2|
        have hCwNN : 0 ≤ C_wL1 := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ => abs_nonneg _
        let Mφ : ℝ := max Bφ0 0
        have hMφNN : 0 ≤ Mφ := le_max_right _ 0
        obtain ⟨η₁, hη₁Pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp (hKzComp.uniformContinuousOn_of_continuous hΦdtCont.continuousOn)
          (ε / (4 * (volume.real B_tx + 1))) (by positivity)
        obtain ⟨η₂, hη₂Pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp (hKzComp.uniformContinuousOn_of_continuous hφ.continuous.continuousOn)
          (ε / (4 * (C_wL1 + 1))) (by positivity)
        obtain ⟨N_T, hNT⟩ := hTkUnif (min 1 (min η₁ η₂) / 2) (by positivity)
        let δ_L2 : ℝ := (ε / (4 * (Mφ + 1) * (Real.sqrt (volume.real B_tx) + 1))) ^ 2
        have hδL2Pos : 0 < δ_L2 := by dsimp only [δ_L2]; positivity
        obtain ⟨N_w, hNw⟩ := Metric.tendsto_atTop.mp hwL2 δ_L2 hδL2Pos
        refine ⟨max N_T N_w, fun k hk => ?_⟩
        have hCloseT (p : ℝ × ℝ) (hp : p ∈ B_tx) : |T_k k p.1 p.2 - T p.1 p.2| ≤ min 1 (min η₁ η₂) / 2 :=
          hNT k ((le_max_left _ _).trans hk) p hp
        have hTMem (p : ℝ × ℝ) (hp : p ∈ B_tx) : (p.1, T p.1 p.2) ∈ K_z :=
          ⟨⟨by linarith only [hp.1.1, hδtPos], by linarith only [hp.1.2, hδtPos]⟩,
           ⟨by linarith only [measureReal_nonneg (μ := ν (clampUnitTime p.1)) (s := Ici p.2)], by linarith only [hTailLeM p.1 p.2]⟩⟩
        have hTkMem (p : ℝ × ℝ) (hp : p ∈ B_tx) : (p.1, T_k k p.1 p.2) ∈ K_z := by
          have h1 := abs_le.mp ((hCloseT p hp).trans (by linarith only [min_le_left (1 : ℝ) (min η₁ η₂), hη₁Pos, hη₂Pos]))
          change p.1 ∈ Icc (0 : ℝ) 1 ∧ T_k k p.1 p.2 ∈ Icc (-1) (M + 1)
          exact ⟨(hTMem p hp).1, ⟨by linarith only [h1.1, measureReal_nonneg (μ := ν (clampUnitTime p.1)) (s := Ici p.2), min_le_left (1 : ℝ) (min η₁ η₂)],
            by linarith only [h1.2, hTailLeM p.1 p.2, min_le_left (1 : ℝ) (min η₁ η₂)]⟩⟩
        have hL2Small : (∫ p in B_tx, |w_k k p.1 p.2 - w p.1 p.2|) ≤ Real.sqrt (volume.real B_tx) * Real.sqrt δ_L2 := by
          have hL2B : (∫ p in B_tx, (w_k k p.1 p.2 - w p.1 p.2) ^ 2) ≤ δ_L2 := by
            have h1 := hNw k ((le_max_right _ _).trans hk)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
            have hEq : (∫ p in B_tx, (w_k k p.1 p.2 - w p.1 p.2) ^ 2) = ∫ p in B_tx, (w_k k p.1 p.2 - w₀ p) ^ 2 :=
              setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp => by
                dsimp only [w₀]; rw [Set.indicator_of_mem (hBtxSubPad hp)]; rfl
            rw [hEq]
            have hwkComp : HasCompactSupport (fun p : ℝ × ℝ => w_k k p.1 p.2) := by
              let R_all : ℝ := max (1 - δ_t / 2) (R_box + 1) + (α_k k).rOut + 1
              refine (isCompact_closedBall (0 : ℝ × ℝ) R_all).of_isClosed_subset (isClosed_tsupport _)
                (closure_minimal (fun p hp => by
                  by_contra hNot; apply Function.mem_support.mp hp; dsimp only [w_k]
                  refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
                  dsimp only [Pi.zero_apply]
                  by_cases hq : ‖q‖ ≤ (α_k k).rOut
                  · have hOut : p - q ∉ B_pad := fun hIn => by
                      apply hNot; rw [Metric.mem_closedBall, dist_zero_right]
                      have hInN : ‖p - q‖ ≤ max (1 - δ_t / 2) (R_box + 1) := by
                        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                        exact max_le (abs_le.mpr ⟨by linarith only [hIn.1.1, hδtPos, hRboxPos, le_max_left (1 - δ_t / 2) (R_box + 1)],
                          hIn.1.2.trans (le_max_left _ _)⟩) ((abs_le.mpr hIn.2).trans (le_max_right _ _))
                      calc ‖p‖ = ‖(p - q) + q‖ := by rw [sub_add_cancel]
                        _ ≤ ‖p - q‖ + ‖q‖ := norm_add_le _ _
                        _ ≤ R_all := by dsimp only [R_all]; linarith only [hInN, hq]
                    dsimp only [w₀]; rw [Set.indicator_of_notMem hOut, mul_zero]
                  · have hK0 := (hKProps k).2.2.2.2.2 q (lt_of_not_ge hq); dsimp only at hK0
                    dsimp only [K_k, a_k]; rw [hK0, zero_mul]) Metric.isClosed_closedBall)
            have hAllInt : Integrable (fun p : ℝ × ℝ => (w_k k p.1 p.2 - w₀ p) ^ 2) volume :=
              (((hwkCont k).memLp_of_hasCompactSupport hwkComp).sub hw₀Lp).integrable_sq
            exact (setIntegral_le_integral hAllInt (Eventually.of_forall fun _ => sq_nonneg _)).trans h1.le
          have hwkLp : MemLp (fun p : ℝ × ℝ => w_k k p.1 p.2) 2 (volume.restrict B_tx) := by
            obtain ⟨Mw, hMw⟩ := (hBtxComp.image (hwkCont k).norm).bddAbove
            exact MemLp.of_bound (hwkCont k).aestronglyMeasurable (max Mw 0)
              ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp => (hMw ⟨p, hp, rfl⟩).trans (le_max_left _ 0))
          have hwLpB : MemLp (Function.uncurry w) 2 (volume.restrict B_tx) :=
            (hw₀Lp.mono_measure Measure.restrict_le_self).ae_eq
              ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp => Set.indicator_of_mem (hBtxSubPad hp) _)
          exact setIntegral_abs_le_sqrt_mul_sqrt_sq (measurableSet_Icc.prod measurableSet_Icc)
            hBtxComp.measure_lt_top (hwkLp.sub hwLpB) hL2B
        have hI1 : IntegrableOn (fun p : ℝ × ℝ => Φ_dt p.1 (T_k k p.1 p.2) + φ (p.1, T_k k p.1 p.2) * w_k k p.1 p.2) B_tx :=
          (((hΦdtCont.comp (continuous_fst.prodMk (hTkCont k))).add
            ((hφ.continuous.comp (continuous_fst.prodMk (hTkCont k))).mul (hwkCont k))).continuousOn).integrableOn_compact hBtxComp
        have hI2 : IntegrableOn (fun p : ℝ × ℝ => Φ_dt p.1 (T p.1 p.2) + φ (p.1, T p.1 p.2) * w p.1 p.2) B_tx :=
          ((hΦdtCont.comp_continuousOn (continuousOn_fst.prodMk (hTailCont.mono (hBtxSubPad.trans hBpadIn)))).integrableOn_compact hBtxComp).add
            ((hWInt.norm.const_mul Mφ).mono'
              (((hφ.continuous.comp_continuousOn (continuousOn_fst.prodMk (hTailCont.mono (hBtxSubPad.trans hBpadIn)))).aestronglyMeasurable
                (measurableSet_Icc.prod measurableSet_Icc)).mul hWInt.aestronglyMeasurable)
              (Eventually.of_forall fun p => by rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hφBnd _) (norm_nonneg _)))
        have hDiffInt : IntegrableOn (fun p : ℝ × ℝ => |w_k k p.1 p.2 - w p.1 p.2|) B_tx :=
          (((hwkCont k).continuousOn.integrableOn_compact hBtxComp).sub hWInt).abs
        have hDom : IntegrableOn (fun p : ℝ × ℝ => ε / (4 * (volume.real B_tx + 1)) +
            (Mφ * |w_k k p.1 p.2 - w p.1 p.2| + (ε / (4 * (C_wL1 + 1))) * |w p.1 p.2|)) B_tx :=
          (integrableOn_const (hs := hBtxComp.measure_lt_top.ne)).add ((hDiffInt.const_mul Mφ).add (hWInt.abs.const_mul _))
        rw [Real.dist_eq, ← integral_sub hI1 hI2, ← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
        have hLe := setIntegral_mono_on (hI1.sub hI2).norm hDom (measurableSet_Icc.prod measurableSet_Icc) fun p hp => by
          dsimp only [Pi.sub_apply]
          rw [Real.norm_eq_abs]
          have hSplit : (Φ_dt p.1 (T_k k p.1 p.2) + φ (p.1, T_k k p.1 p.2) * w_k k p.1 p.2) -
              (Φ_dt p.1 (T p.1 p.2) + φ (p.1, T p.1 p.2) * w p.1 p.2) =
              (Φ_dt p.1 (T_k k p.1 p.2) - Φ_dt p.1 (T p.1 p.2)) +
              (φ (p.1, T_k k p.1 p.2) * (w_k k p.1 p.2 - w p.1 p.2) +
               (φ (p.1, T_k k p.1 p.2) - φ (p.1, T p.1 p.2)) * w p.1 p.2) := by ring
          rw [hSplit]
          have h1 : |Φ_dt p.1 (T_k k p.1 p.2) - Φ_dt p.1 (T p.1 p.2)| ≤ ε / (4 * (volume.real B_tx + 1)) := by
            have hDist : dist (p.1, T_k k p.1 p.2) (p.1, T p.1 p.2) < η₁ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
              exact (hCloseT p hp).trans_lt (by linarith only [min_le_right (1 : ℝ) (min η₁ η₂), min_le_left η₁ η₂, hη₁Pos, hη₂Pos])
            have hCl := hη₁ _ (hTkMem p hp) _ (hTMem p hp) hDist; rw [Real.dist_eq] at hCl; exact hCl.le
          have h2 : |φ (p.1, T_k k p.1 p.2) * (w_k k p.1 p.2 - w p.1 p.2)| ≤ Mφ * |w_k k p.1 p.2 - w p.1 p.2| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hφBnd _) (abs_nonneg _)
          have h3 : |(φ (p.1, T_k k p.1 p.2) - φ (p.1, T p.1 p.2)) * w p.1 p.2| ≤ (ε / (4 * (C_wL1 + 1))) * |w p.1 p.2| := by
            rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hDist : dist (p.1, T_k k p.1 p.2) (p.1, T p.1 p.2) < η₂ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
              exact (hCloseT p hp).trans_lt (by linarith only [min_le_right (1 : ℝ) (min η₁ η₂), min_le_right η₁ η₂, hη₁Pos, hη₂Pos])
            have hCl := hη₂ _ (hTkMem p hp) _ (hTMem p hp) hDist; rw [Real.dist_eq] at hCl; exact hCl.le
          have hTri1 := abs_add_le (Φ_dt p.1 (T_k k p.1 p.2) - Φ_dt p.1 (T p.1 p.2))
            (φ (p.1, T_k k p.1 p.2) * (w_k k p.1 p.2 - w p.1 p.2) + (φ (p.1, T_k k p.1 p.2) - φ (p.1, T p.1 p.2)) * w p.1 p.2)
          have hTri2 := abs_add_le (φ (p.1, T_k k p.1 p.2) * (w_k k p.1 p.2 - w p.1 p.2))
            ((φ (p.1, T_k k p.1 p.2) - φ (p.1, T p.1 p.2)) * w p.1 p.2)
          linarith only [hTri1, hTri2, h1, h2, h3]
        have hWabs : IntegrableOn (fun p : ℝ × ℝ => |w p.1 p.2|) B_tx := hWInt.abs
        have hTerm23 : IntegrableOn (fun p : ℝ × ℝ => Mφ * |w_k k p.1 p.2 - w p.1 p.2| +
            (ε / (4 * (C_wL1 + 1))) * |w p.1 p.2|) B_tx :=
          (hDiffInt.const_mul Mφ).add (hWabs.const_mul _)
        rw [integral_add (integrableOn_const (C := ε / (4 * (volume.real B_tx + 1))) (hs := hBtxComp.measure_lt_top.ne))
          hTerm23, integral_add (hDiffInt.const_mul Mφ) (hWabs.const_mul _),
          setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at hLe
        have hB1 : volume.real B_tx * (ε / (4 * (volume.real B_tx + 1))) ≤ ε / 4 := by
          have hF : volume.real B_tx / (volume.real B_tx + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc volume.real B_tx * (ε / (4 * (volume.real B_tx + 1))) = (volume.real B_tx / (volume.real B_tx + 1)) * (ε / 4) := by
                field_simp [(by linarith : volume.real B_tx + 1 ≠ 0)]
            _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hF (by positivity)
            _ = ε / 4 := one_mul _
        have hB2 : Mφ * (∫ p in B_tx, |w_k k p.1 p.2 - w p.1 p.2|) ≤ ε / 4 := by
          have h1 := mul_le_mul_of_nonneg_left hL2Small hMφNN
          have h2 : Mφ * (Real.sqrt (volume.real B_tx) * Real.sqrt δ_L2) ≤ ε / 4 := by
            rw [Real.sqrt_sq (by positivity : 0 ≤ ε / (4 * (Mφ + 1) * (Real.sqrt (volume.real B_tx) + 1)))]
            have hF1 : Mφ * Real.sqrt (volume.real B_tx) ≤ (Mφ + 1) * (Real.sqrt (volume.real B_tx) + 1) := by
              nlinarith only [hMφNN, Real.sqrt_nonneg (volume.real B_tx)]
            have h3 := mul_le_mul_of_nonneg_right hF1 (by positivity : 0 ≤ ε / (4 * (Mφ + 1) * (Real.sqrt (volume.real B_tx) + 1)))
            have h4 : (Mφ + 1) * (Real.sqrt (volume.real B_tx) + 1) *
                (ε / (4 * (Mφ + 1) * (Real.sqrt (volume.real B_tx) + 1))) = ε / 4 := by
              field_simp [(by linarith only [hMφNN] : Mφ + 1 ≠ 0),
                (by linarith only [Real.sqrt_nonneg (volume.real B_tx)] : Real.sqrt (volume.real B_tx) + 1 ≠ 0)]
            linarith only [h3, h4, show Mφ * (Real.sqrt (volume.real B_tx) * (ε / (4 * (Mφ + 1) * (Real.sqrt (volume.real B_tx) + 1)))) =
              (Mφ * Real.sqrt (volume.real B_tx)) * (ε / (4 * (Mφ + 1) * (Real.sqrt (volume.real B_tx) + 1))) by ring]
          exact h1.trans h2
        have hB3 : (ε / (4 * (C_wL1 + 1))) * C_wL1 ≤ ε / 4 := by
          have hF : C_wL1 / (C_wL1 + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc (ε / (4 * (C_wL1 + 1))) * C_wL1 = (C_wL1 / (C_wL1 + 1)) * (ε / 4) := by
                field_simp [(by linarith : C_wL1 + 1 ≠ 0)]
            _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hF (by positivity)
            _ = ε / 4 := one_mul _
        exact hLe.trans_lt (by change _ < ε; dsimp only [C_wL1] at hB3; linarith only [hB1, hB2, hB3, hε])
      exact tendsto_nhds_unique hTend (tendsto_const_nhds.congr fun k => (hEqZeroK k).symm)
    -- Split `hLimZero` into Term 1 (= `∫ G_inv * ∂_t φ`) + Term 2 (= `∫ v * φ`)!
    have hIT1 : IntegrableOn (fun p : ℝ × ℝ => Φ_dt p.1 (T p.1 p.2)) B_tx :=
      (hΦdtCont.comp_continuousOn (continuousOn_fst.prodMk (hTailCont.mono (hBtxSubPad.trans hBpadIn)))).integrableOn_compact hBtxComp
    have hIT2 : IntegrableOn (fun p : ℝ × ℝ => φ (p.1, T p.1 p.2) * w p.1 p.2) B_tx := by
      haveI : IsFiniteMeasure (volume.restrict B_tx) := ⟨by rw [Measure.restrict_apply_univ]; exact hBtxComp.measure_lt_top⟩
      have hW0Int : IntegrableOn w₀ B_tx := (hw₀Lp.mono_measure Measure.restrict_le_self).integrable one_le_two
      have hWInt : IntegrableOn (Function.uncurry w) B_tx :=
        hW0Int.congr_fun (fun p hp => Set.indicator_of_mem (hBtxSubPad hp) _) (measurableSet_Icc.prod measurableSet_Icc)
      exact (hWInt.norm.const_mul (max Bφ0 0)).mono'
        (((hφ.continuous.comp_continuousOn (continuousOn_fst.prodMk (hTailCont.mono (hBtxSubPad.trans hBpadIn)))).aestronglyMeasurable
          (measurableSet_Icc.prod measurableSet_Icc)).mul hWInt.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hφBnd _) (norm_nonneg _))
    rw [integral_add hIT1 hIT2] at hLimZero
    -- Term 1 = `∫ p, G_inv p * fderiv ℝ φ p (1, 0)` via Fubini + `y ≤ T(t, x) ↔ x ≤ G_inv(t, y)`!
    have hTerm1Eq : (∫ p in B_tx, Φ_dt p.1 (T p.1 p.2)) = ∫ p : ℝ × ℝ, G_inv p * fderiv ℝ φ p (1, 0) := by
      have hIT1P : Integrable (fun p : ℝ × ℝ => Φ_dt p.1 (T p.1 p.2))
          ((volume.restrict (Icc δ_t (1 - δ_t))).prod (volume.restrict (Icc (-R_box) R_box))) := by
        unfold IntegrableOn at hIT1; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hIT1
      rw [show B_tx = Icc δ_t (1 - δ_t) ×ˢ Icc (-R_box) R_box from rfl, Measure.volume_eq_prod,
        ← Measure.prod_restrict, integral_prod _ hIT1P]
      have hSliceFub (t : ℝ) (ht : t ∈ Icc δ_t (1 - δ_t)) :
          (∫ x in Icc (-R_box) R_box, Φ_dt t (T t x)) =
            ∫ y in Ioo 0 M, (G_inv (t, y) + R_box) * fderiv ℝ φ (t, y) (1, 0) := by
        have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [ht.1, hδtPos], by linarith only [ht.2, hδtPos]⟩
        have hEq1 : (∫ x in Icc (-R_box) R_box, Φ_dt t (T t x)) =
            ∫ x in Icc (-R_box) R_box, ∫ y in Ioo 0 M, if y ≤ T t x then fderiv ℝ φ (t, y) (1, 0) else 0 := by
          refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
          dsimp only [Φ_dt]
          have hSubY : Ioc 0 (T t x) ⊆ Ioc 0 M := fun y hy => ⟨hy.1, hy.2.trans (hTailLeM t x)⟩
          rw [intervalIntegral.integral_of_le measureReal_nonneg, ← Measure.restrict_restrict_of_subset hSubY,
            ← integral_indicator measurableSet_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
          by_cases h : y ≤ T t x
          · rw [Set.indicator_of_mem (show y ∈ Ioc 0 (T t x) from ⟨hy.1, h⟩), if_pos h]
          · have hNot : y ∉ Ioc 0 (T t x) := fun h' => h h'.2
            rw [Set.indicator_of_notMem hNot, if_neg h]
        rw [hEq1]
        have hIntXY : Integrable (fun xy : ℝ × ℝ => if xy.2 ≤ T t xy.1 then fderiv ℝ φ (t, xy.2) (1, 0) else 0)
            ((volume.restrict (Icc (-R_box) R_box)).prod (volume.restrict (Ioo 0 M))) := by
          haveI : IsFiniteMeasure (volume.restrict (Icc (-R_box) R_box)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
          haveI : IsFiniteMeasure (volume.restrict (Ioo 0 M)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
          have hMeas : Measurable (fun xy : ℝ × ℝ => if xy.2 ≤ T t xy.1 then fderiv ℝ φ (t, xy.2) (1, 0) else 0) :=
            Measurable.ite (isClosed_le continuous_snd ((hSliceCont t htIoo).comp continuous_fst)).measurableSet
              (hφDtCont.measurable.comp (measurable_const.prodMk measurable_snd)) measurable_const
          exact (integrable_const (max Bφt 0)).mono' hMeas.aestronglyMeasurable
            (Eventually.of_forall fun xy => by split_ifs; exact hφtBnd _; rw [norm_zero]; exact le_max_right _ 0)
        rw [integral_integral_swap hIntXY]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        have hRange := (hSlice t htIoo).1 y hy |>.1
        have hEqX : (∫ x in Icc (-R_box) R_box, if y ≤ T t x then fderiv ℝ φ (t, y) (1, 0) else 0) =
            ∫ x in Icc (-R_box) (G_inv (t, y)), fderiv ℝ φ (t, y) (1, 0) := by
          have hSub : Icc (-R_box) (G_inv (t, y)) ⊆ Icc (-R_box) R_box := fun x hx =>
            ⟨hx.1, hx.2.trans (by linarith only [hRange.2])⟩
          symm
          rw [← Measure.restrict_restrict_of_subset hSub, ← integral_indicator measurableSet_Icc]
          refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
          by_cases h : x ≤ G_inv (t, y)
          · rw [Set.indicator_of_mem (show x ∈ Icc (-R_box) (G_inv (t, y)) from ⟨hx.1, h⟩),
              if_pos ((hSlice t htIoo).2.1 x y hy |>.mp h)]
          · have hNot : x ∉ Icc (-R_box) (G_inv (t, y)) := fun h' => h h'.2
            rw [Set.indicator_of_notMem hNot,
              if_neg (fun hyT => h ((hSlice t htIoo).2.1 x y hy |>.mpr hyT))]
        rw [hEqX, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hRange.1]), sub_neg_eq_add]
      rw [setIntegral_congr_fun measurableSet_Icc hSliceFub]
      have hConst0 : (∫ t in Icc δ_t (1 - δ_t), ∫ y in Ioo 0 M, R_box * fderiv ℝ φ (t, y) (1, 0)) = 0 := by
        have hIntC : Integrable (fun p : ℝ × ℝ => R_box * fderiv ℝ φ p (1, 0))
            ((volume.restrict (Icc δ_t (1 - δ_t))).prod (volume.restrict (Ioo 0 M))) := by
          haveI : IsFiniteMeasure (volume.restrict (Icc δ_t (1 - δ_t))) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
          haveI : IsFiniteMeasure (volume.restrict (Ioo 0 M)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
          exact (integrable_const (R_box * max Bφt 0)).mono' (continuous_const.mul hφDtCont).aestronglyMeasurable
            (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hRboxPos]; exact mul_le_mul_of_nonneg_left (hφtBnd p) hRboxPos.le)
        rw [integral_integral_swap hIntC]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
        rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith only [hδtLt]),
          intervalIntegral.integral_const_mul]
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := δ_t) (b := 1 - δ_t)
          (f := fun t => φ (t, y)) (f' := fun t => fderiv ℝ φ (t, y) (1, 0))
          (fun t _ => ((hφ.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))))
          ((hφDtCont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        rw [hFTC]
        have h1 : φ (1 - δ_t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith only [(hφTimeSub _ h).2, hδtPos]
        have h0 : φ (δ_t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith only [(hφTimeSub _ h).1, hδtPos]
        rw [h1, h0, sub_self, mul_zero]
      have hIntG : Integrable (fun p : ℝ × ℝ => G_inv p * fderiv ℝ φ p (1, 0))
          ((volume.restrict (Icc δ_t (1 - δ_t))).prod (volume.restrict (Ioo 0 M))) := by
        haveI : IsFiniteMeasure (volume.restrict (Icc δ_t (1 - δ_t))) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
        haveI : IsFiniteMeasure (volume.restrict (Ioo 0 M)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        have hSub : Icc δ_t (1 - δ_t) ×ˢ Ioo 0 M ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M :=
          Set.prod_mono (fun t ht => ⟨by linarith only [ht.1, hδtPos], by linarith only [ht.2, hδtPos]⟩) Subset.rfl
        have hGM : AEStronglyMeasurable G_inv ((volume.restrict (Icc δ_t (1 - δ_t))).prod (volume.restrict (Ioo 0 M))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hGMeas.aestronglyMeasurable.mono_measure (Measure.restrict_mono hSub le_rfl)
        refine (integrable_const (R_s * max Bφt 0)).mono' (hGM.mul hφDtCont.aestronglyMeasurable) ?_
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)).mono fun p hp => ?_
        have hR := (hSlice p.1 (hSub hp).1).1 p.2 hp.2 |>.1
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_le.mpr hR) (hφtBnd p) (abs_nonneg _) hRsPos.le
      have hIntR : Integrable (fun p : ℝ × ℝ => R_box * fderiv ℝ φ p (1, 0))
          ((volume.restrict (Icc δ_t (1 - δ_t))).prod (volume.restrict (Ioo 0 M))) := by
        haveI : IsFiniteMeasure (volume.restrict (Icc δ_t (1 - δ_t))) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
        haveI : IsFiniteMeasure (volume.restrict (Ioo 0 M)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        exact (integrable_const (R_box * max Bφt 0)).mono' (continuous_const.mul hφDtCont).aestronglyMeasurable
          (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hRboxPos]; exact mul_le_mul_of_nonneg_left (hφtBnd p) hRboxPos.le)
      have hSplit : (∫ t in Icc δ_t (1 - δ_t), ∫ y in Ioo 0 M, (G_inv (t, y) + R_box) * fderiv ℝ φ (t, y) (1, 0)) =
          (∫ t in Icc δ_t (1 - δ_t), ∫ y in Ioo 0 M, G_inv (t, y) * fderiv ℝ φ (t, y) (1, 0)) +
          (∫ t in Icc δ_t (1 - δ_t), ∫ y in Ioo 0 M, R_box * fderiv ℝ φ (t, y) (1, 0)) := by
        have hIntGR : Integrable (fun p : ℝ × ℝ => G_inv p * fderiv ℝ φ p (1, 0) + R_box * fderiv ℝ φ p (1, 0))
            ((volume.restrict (Icc δ_t (1 - δ_t))).prod (volume.restrict (Ioo 0 M))) := hIntG.add hIntR
        rw [← integral_prod _ hIntG, ← integral_prod _ hIntR, ← integral_add hIntG hIntR,
          integral_prod _ hIntGR]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => setIntegral_congr_fun measurableSet_Ioo fun y _ => by ring
      rw [hSplit, hConst0, add_zero, ← integral_prod _ hIntG, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        have hNot : p ∉ tsupport (fderiv ℝ φ) := fun h => hp (by
          have hIn := tsupport_fderiv_subset ℝ h
          exact ⟨⟨by linarith only [(hφTimeSub p hIn).1, hδtPos], by linarith only [(hφTimeSub p hIn).2, hδtPos]⟩, (hφSub hIn).2⟩)
        simp [image_eq_zero_of_notMem_tsupport hNot]
    -- Term 2 = `∫ p, v p * φ p` via `hMapEq` (`Measure.map Φ = μ_ρ`) and `T(t, G_inv(t, y)) = y`!
    have hTerm2Eq : (∫ p in B_tx, φ (p.1, T p.1 p.2) * w p.1 p.2) = ∫ p : ℝ × ℝ, v p * φ p := by
      have hOut0 : (∫ p in B_tx, φ (p.1, T p.1 p.2) * w p.1 p.2) =
          ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), φ (p.1, T p.1 p.2) * w p.1 p.2 := by
        symm
        refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_Ioo.prod MeasurableSet.univ)
          (hBtxSubPad.trans hBpadIn) fun p hp => ?_
        have hpNot : p ∉ B_tx := hp.2
        by_cases ht : p.1 ∈ Icc δ_t (1 - δ_t)
        · have hxOut : R_s < |p.2| := by
            have hxNot : p.2 ∉ Icc (-R_box) R_box := fun h => hpNot ⟨ht, h⟩
            rw [mem_Icc, not_and_or, not_le, not_le] at hxNot; rw [lt_abs]
            dsimp only [R_box] at hxNot
            rcases hxNot with h | h; exact Or.inr (by linarith); exact Or.inl (by linarith)
          have hT0orM : T p.1 p.2 = 0 ∨ T p.1 p.2 = M := by
            rcases lt_abs.mp hxOut with hxHi | hxLo
            · left; have hSub : Ici p.2 ⊆ (Icc (-R_s) R_s)ᶜ := fun z hz hIn => by linarith only [hxHi, mem_Ici.mp hz, hIn.2]
              dsimp only [T]; rw [measureReal_def, measure_mono_null hSub (hSuppν _), ENNReal.toReal_zero]
            · right; have hComp : (Ici p.2)ᶜ ⊆ (Icc (-R_s) R_s)ᶜ := fun z hz hIn => hz (show p.2 ≤ z by linarith only [hxLo, hIn.1])
              have hAdd := measure_add_measure_compl (s := Ici p.2) (μ := ν (clampUnitTime p.1)) measurableSet_Ici
              rw [measure_mono_null hComp (hSuppν _), add_zero, hReg.total] at hAdd
              dsimp only [T]; rw [measureReal_def, hAdd, ENNReal.toReal_ofReal hM0.le]
          rcases hT0orM with h0 | hM
          · rw [h0, image_eq_zero_of_notMem_tsupport fun h => (hφSub h).2.1.ne rfl, zero_mul]
          · rw [hM, image_eq_zero_of_notMem_tsupport fun h => (hφSub h).2.2.ne rfl, zero_mul]
        · have hNot : (p.1, T p.1 p.2) ∉ tsupport φ := fun h => ht ⟨by linarith only [(hφTimeSub _ h).1, hδtPos],
            by linarith only [(hφTimeSub _ h).2, hδtPos]⟩
          rw [image_eq_zero_of_notMem_tsupport hNot, zero_mul]
      rw [hOut0]
      have hEqWD : (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), φ (p.1, T p.1 p.2) * w p.1 p.2) =
          ∫ q : ℝ × ℝ, φ (q.1, T q.1 q.2) * u_m q ∂regularLimitWeightedMeasure ν := by
        unfold regularLimitWeightedMeasure
        rw [integral_withDensity_eq_integral_toReal_smul hρMeas' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ => ?_
        dsimp only [w, ρ]
        rw [ENNReal.toReal_ofReal (hρNN q.1 q.2), smul_eq_mul]; ring
      rw [hEqWD]
      have hMeasIntegrand : AEStronglyMeasurable (fun q : ℝ × ℝ => φ (q.1, T q.1 q.2) * u_m q) (regularLimitWeightedMeasure ν) := by
        have hTM : AEStronglyMeasurable (fun q : ℝ × ℝ => (q.1, T q.1 q.2)) (regularLimitWeightedMeasure ν) := by
          unfold regularLimitWeightedMeasure
          have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => (q.1, T q.1 q.2))
              (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
            (continuousOn_fst.prodMk hTailCont).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
          exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
        exact (hφ.continuous.comp_aestronglyMeasurable hTM).mul humMeas.aestronglyMeasurable
      rw [← hMapEq, integral_map hΦMeas (by rwa [hMapEq])]
      have hEqBox : (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M, φ (p.1, T p.1 (G_inv p)) * u_m (p.1, G_inv p)) =
          ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 M, v p * φ p := by
        refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
        dsimp only [T, G_inv, v]
        rw [(hSlice p.1 hp.1).1 p.2 hp.2 |>.2]; ring
      rw [hEqBox]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hp (hφSub h), mul_zero]
    rw [hTerm1Eq, hTerm2Eq] at hLimZero
    linarith only [hLimZero]
  · -- Empty support: `φ = 0` identically
    have hφ0 : φ = 0 := funext fun p => image_eq_zero_of_notMem_tsupport fun h => hEmp ⟨p, h⟩
    simp [hφ0]

end

end AggarwalHuang
