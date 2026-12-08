import AggarwalHuang.EllipticContinuumRegularity
import AggarwalHuang.EllipticInverseHeightLimit

/-!
# Weak-to-Classical Regularity for the 2D Inverse-Height Equation

This module upgrades any continuous weak solution `G` of the nonlinear inverse-height
Euler–Lagrange equation on an open set `Ω ⊆ ℝ × ℝ` with weak `L²_loc` partials `(v, g_y)`
and uniform vertical ellipticity `c_lo ≤ -g_y ≤ c_hi` a.e. to a classical `C²` solution of
`SatisfiesInverseHeightEquation`:

1. **Part 1 — 2D `L²` Mollification & Weak Derivatives**:
   `prodMollify_L2_contraction`, `prodMollify_L2_tendsto`, `weak_mollify_fderiv`, and
   `weak_diffQuotient_L2_bound` (`∫_{B(p₀, 3R)} ((G(p + h e) - G p)/h)² ≤ ∫_{B(p₀, 4R)} g_e²`).
2. **Part 2 — Weak Caccioppoli, Weak Annulus Poincaré, and Weak Widman Hole-Filling**:
   `weak_pde_of_contDiff1_bdd`, `weak_caccioppoli_ball`, `weak_sqAnnulus_poincare_2d`, and
   `weak_widman_holder` for `IsWeakDivEllipticRHS Ω a 0 0 w g_t g_y` with merely measurable
   bounded `lam ≤ a ≤ Lam` a.e. and continuous `w`.
3. **Part 3 — Difference-Quotient Bootstrap (`weakEL_to_classical_inverseHeight`)**:
   - Pass 1 (De Giorgi–Nash / Widman): difference quotients `w_h` of `G` are uniformly bounded
     and uniformly `C^{0, α}` → `G ∈ C^{1, α}` with `F_t =ᵐ v`, `F_y =ᵐ g_y`.
   - Pass 2 (Schauder): secant coefficients `a_h(p) = inverseHeightSecant (F_y (p + h e)) (F_y p)`
     are uniformly `C^{0, α}` → `schauder_interior_holder_of_weakDivElliptic` gives uniform
     `C^{1, α/2}` on `w_h` → `F_t, F_y ∈ C¹(Ω)` → `satisfiesInverseHeightEquation_of_weakEL_contDiff`
     yields `ContDiffOn ℝ 2 G Ω ∧ ∀ p ∈ Ω, SatisfiesInverseHeightEquation G p`.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter Finset
open scoped BigOperators Topology Real ENNReal NNReal Convolution

noncomputable section

/-! ### Part 1: 2D `L²` Mollification, Weak Derivative Mollification, and Difference-Quotient `L²` Bound -/

/-- Scalar mollification `(φ.normed volume) ⋆ h` on `ℝ × ℝ`. -/
def prodMollify (φ : ContDiffBump (0 : ℝ × ℝ)) (h : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h

/-- Jensen + Tonelli `L²` contraction for `prodMollify`:
`prodMollify φ h` lies in `L²(ℝ × ℝ)` with `∫ (prodMollify φ h)² ≤ ∫ h²`. -/
lemma prodMollify_L2_contraction (φ : ContDiffBump (0 : ℝ × ℝ)) {h : ℝ × ℝ → ℝ}
    (hh : MemLp h 2 volume) :
    MemLp (prodMollify φ h) 2 volume ∧
    (∫ z : ℝ × ℝ, (prodMollify φ h z) ^ 2) ≤ ∫ z : ℝ × ℝ, (h z) ^ 2 := by
  let ρ : ℝ × ℝ → ℝ := φ.normed volume
  have hρNN : ∀ t, 0 ≤ ρ t := fun t => φ.nonneg_normed t
  have hρInt : Integrable ρ volume := φ.integrable_normed
  have hρOne : (∫ t : ℝ × ℝ, ρ t) = 1 := φ.integral_normed
  have hρCont : Continuous ρ := φ.continuous_normed
  have hρSupp : HasCompactSupport ρ := φ.hasCompactSupport_normed
  obtain ⟨B, hBNN, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ × ℝ, ρ t ≤ B := by
    obtain ⟨B, hB⟩ := (hρSupp.isCompact.image hρCont).bddAbove
    refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ tsupport ρ
    · exact (hB ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht]; exact le_max_right _ _
  have hMeasH : AEStronglyMeasurable h volume := hh.aestronglyMeasurable
  have hhSqInt : Integrable (fun z : ℝ × ℝ => (h z) ^ 2) volume := hh.integrable_sq
  let h₀ : ℝ × ℝ → ℝ := hMeasH.mk h
  have hh₀Meas : StronglyMeasurable h₀ := hMeasH.stronglyMeasurable_mk
  have hh₀AE : h =ᵐ[volume] h₀ := hMeasH.ae_eq_mk
  have hh₀SqInt : Integrable (fun z : ℝ × ℝ => (h₀ z) ^ 2) volume :=
    hhSqInt.congr (hh₀AE.mono fun _ hp => by dsimp only; rw [hp])
  have hMollEq (z : ℝ × ℝ) : prodMollify φ h z = ∫ t : ℝ × ℝ, ρ t * h₀ (z - t) := by
    unfold prodMollify MeasureTheory.convolution
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    have hSubAE : (fun t : ℝ × ℝ => h (z - t)) =ᵐ[volume] (fun t : ℝ × ℝ => h₀ (z - t)) :=
      (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae_eq_comp hh₀AE
    filter_upwards [hSubAE] with t ht; rw [ht]
  have hPointwise (z : ℝ × ℝ) : (prodMollify φ h z) ^ 2 ≤ ∫ t : ℝ × ℝ, ρ t * (h₀ (z - t)) ^ 2 := by
    have hShiftSq : Integrable (fun t : ℝ × ℝ => (h₀ (z - t)) ^ 2) volume :=
      (Measure.measurePreserving_sub_left volume z).integrable_comp_emb
        (MeasurableEquiv.subLeft z).measurableEmbedding |>.mpr hh₀SqInt
    have hIntSq : Integrable (fun t : ℝ × ℝ => ρ t * (h₀ (z - t)) ^ 2) volume :=
      Integrable.mono' (hShiftSq.const_mul B)
        (hρCont.aestronglyMeasurable.mul
          ((hh₀Meas.comp_measurable (measurable_const.sub measurable_id)).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρNN t) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hB t) (sq_nonneg _))
    have hIntLin : Integrable (fun t : ℝ × ℝ => ρ t * h₀ (z - t)) volume := by
      refine Integrable.mono' (hρInt.add hIntSq)
        (hρCont.aestronglyMeasurable.mul
          (hh₀Meas.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρNN t)]
      have hAM : |h₀ (z - t)| ≤ 1 + (h₀ (z - t)) ^ 2 := by
        have h1 : 0 ≤ (|h₀ (z - t)| - 1) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs] at h1; linarith only [h1, abs_nonneg (h₀ (z - t))]
      change ρ t * |h₀ (z - t)| ≤ ρ t + ρ t * (h₀ (z - t)) ^ 2
      nlinarith only [hρNN t, hAM]
    let C := prodMollify φ h z
    have hExp (t : ℝ × ℝ) : ρ t * (h₀ (z - t) - C) ^ 2 =
        (ρ t * (h₀ (z - t)) ^ 2 - (2 * C) * (ρ t * h₀ (z - t))) + C ^ 2 * ρ t := by ring
    have hNN : 0 ≤ ∫ t : ℝ × ℝ, ρ t * (h₀ (z - t) - C) ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hρNN t) (sq_nonneg _)
    simp_rw [hExp] at hNN
    have hIntSub : Integrable (fun t : ℝ × ℝ => ρ t * (h₀ (z - t)) ^ 2 - (2 * C) * (ρ t * h₀ (z - t))) volume :=
      hIntSq.sub (hIntLin.const_mul (2 * C))
    have hIntC2 : Integrable (fun t : ℝ × ℝ => C ^ 2 * ρ t) volume := hρInt.const_mul (C ^ 2)
    rw [integral_add hIntSub hIntC2,
      integral_sub hIntSq (hIntLin.const_mul (2 * C)), integral_const_mul, integral_const_mul,
      hρOne, mul_one, ← hMollEq z] at hNN
    dsimp only [C] at hNN ⊢
    linarith only [hNN]
  have hContMoll : Continuous (prodMollify φ h) :=
    hρSupp.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρCont (hh.locallyIntegrable one_le_two)
  have hLIntLe : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((prodMollify φ h z) ^ 2)) ≤
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((h₀ z) ^ 2) := by
    have h1 : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((prodMollify φ h z) ^ 2)) ≤
        ∫⁻ z : ℝ × ℝ, ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2) := by
      refine lintegral_mono fun z => ?_
      have hShiftSq : Integrable (fun t : ℝ × ℝ => (h₀ (z - t)) ^ 2) volume :=
        (Measure.measurePreserving_sub_left volume z).integrable_comp_emb
          (MeasurableEquiv.subLeft z).measurableEmbedding |>.mpr hh₀SqInt
      have hIntSq : Integrable (fun t : ℝ × ℝ => ρ t * (h₀ (z - t)) ^ 2) volume :=
        Integrable.mono' (hShiftSq.const_mul B)
          (hρCont.aestronglyMeasurable.mul
            ((hh₀Meas.comp_measurable (measurable_const.sub measurable_id)).pow 2).aestronglyMeasurable)
          (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρNN t) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hB t) (sq_nonneg _))
      calc ENNReal.ofReal ((prodMollify φ h z) ^ 2)
          ≤ ENNReal.ofReal (∫ t : ℝ × ℝ, ρ t * (h₀ (z - t)) ^ 2) := ENNReal.ofReal_le_ofReal (hPointwise z)
        _ = ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2) :=
            ofReal_integral_eq_lintegral_ofReal hIntSq (Eventually.of_forall fun t => mul_nonneg (hρNN t) (sq_nonneg _))
    have hMeas2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (ρ p.2 * (h₀ (p.1 - p.2)) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hρCont.measurable.comp measurable_snd).mul
        ((hh₀Meas.measurable.comp (measurable_fst.sub measurable_snd)).pow_const 2))
    have hSwap : (∫⁻ z : ℝ × ℝ, ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2)) =
        ∫⁻ t : ℝ × ℝ, ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2) :=
      lintegral_lintegral_swap hMeas2.aemeasurable
    have hEval : (∫⁻ t : ℝ × ℝ, ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2)) =
        ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((h₀ z) ^ 2) := by
      have hIn (t : ℝ × ℝ) : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (ρ t * (h₀ (z - t)) ^ 2)) =
          ENNReal.ofReal (ρ t) * ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((h₀ z) ^ 2) := by
        simp_rw [ENNReal.ofReal_mul (hρNN t)]
        have hM1 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal ((h₀ (z - t)) ^ 2)) :=
          ENNReal.measurable_ofReal.comp ((hh₀Meas.measurable.comp (measurable_id.sub measurable_const)).pow_const 2)
        rw [lintegral_const_mul _ hM1]
        congr 1
        exact MeasureTheory.lintegral_sub_right_eq_self (fun z => ENNReal.ofReal ((h₀ z) ^ 2)) t
      simp_rw [hIn]
      have hM2 : Measurable (fun t : ℝ × ℝ => ENNReal.ofReal (ρ t)) :=
        ENNReal.measurable_ofReal.comp hρCont.measurable
      rw [lintegral_mul_const _ hM2,
        ← ofReal_integral_eq_lintegral_ofReal hρInt (Eventually.of_forall hρNN),
        hρOne, ENNReal.ofReal_one, one_mul]
    exact h1.trans_eq (hSwap.trans hEval)
  have hh₀Fin : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((h₀ z) ^ 2)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hh₀SqInt (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hMollIntSq : Integrable (fun z : ℝ × ℝ => (prodMollify φ h z) ^ 2) volume := by
    refine ⟨(hContMoll.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hLIntLe.trans_lt hh₀Fin
  have hMollMemLp : MemLp (prodMollify φ h) 2 volume := by
    rw [memLp_two_iff_integrable_sq hContMoll.aestronglyMeasurable]; exact hMollIntSq
  refine ⟨hMollMemLp, ?_⟩
  have hL := ofReal_integral_eq_lintegral_ofReal hMollIntSq (Eventually.of_forall fun _ => sq_nonneg _)
  have hR := ofReal_integral_eq_lintegral_ofReal hh₀SqInt (Eventually.of_forall fun _ => sq_nonneg _)
  have hSqEq : (∫ z : ℝ × ℝ, (h z) ^ 2) = ∫ z : ℝ × ℝ, (h₀ z) ^ 2 :=
    integral_congr_ae (hh₀AE.mono fun _ hp => by dsimp only; rw [hp])
  rw [hSqEq]
  have hLeENN : ENNReal.ofReal (∫ z : ℝ × ℝ, (prodMollify φ h z) ^ 2) ≤
      ENNReal.ofReal (∫ z : ℝ × ℝ, (h₀ z) ^ 2) := by rw [hL, hR]; exact hLIntLe
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hLeENN

/-- Strong `L²(ℝ × ℝ)` convergence `∫ (prodMollify (φ k) h - h)² → 0` as `(φ k).rOut → 0`. -/
lemma prodMollify_L2_tendsto {φ : ℕ → ContDiffBump (0 : ℝ × ℝ)}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0))
    {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 volume) :
    Tendsto (fun k => ∫ z : ℝ × ℝ, (prodMollify (φ k) h z - h z) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ_lp : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (ε / 12))
  have hδNe : δ_lp ≠ 0 := by
    simp only [δ_lp, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.mpr (by positivity)
  obtain ⟨g, hgSupp, hgDiff, hgCont, hgLp⟩ := hh.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδNe
  have hgDiffSq : (∫ z : ℝ × ℝ, (h z - g z) ^ 2) ≤ ε / 12 := by
    have hSubLp : MemLp (h - g) 2 volume := hh.sub hgLp
    have hNorm : ‖hSubLp.toLp (h - g)‖ ≤ Real.sqrt (ε / 12) := by
      rw [Lp.norm_toLp]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgDiff
      simpa only [δ_lp, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using h1
    have hSq : (∫ z : ℝ × ℝ, (h z - g z) ^ 2) = ‖hSubLp.toLp (h - g)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hSubLp.coeFn_toLp] with z hz
      rw [RCLike.inner_apply, conj_trivial, hz, Pi.sub_apply, sq]
    rw [hSq]
    calc ‖hSubLp.toLp (h - g)‖ ^ 2 ≤ (Real.sqrt (ε / 12)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
      _ = ε / 12 := Real.sq_sqrt (by positivity)
  obtain ⟨R_g, hRg⟩ := hgSupp.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  let R₁ := max R_g 0 + 1
  have hVolFin : volume (Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1)) < ⊤ := MeasureTheory.measure_closedBall_lt_top
  let V := volume.real (Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1)) + 1
  have hVPos : 0 < V := by
    dsimp only [V]; linarith only [measureReal_nonneg (μ := volume) (s := Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1))]
  have hUC := hgSupp.uniformContinuous_of_continuous hgCont
  rw [Metric.uniformContinuous_iff] at hUC
  obtain ⟨η, hηPos, hη⟩ := hUC (Real.sqrt (ε / (12 * V))) (Real.sqrt_pos.mpr (by positivity))
  rw [Metric.tendsto_atTop] at hφ
  obtain ⟨N₀, hN₀⟩ := hφ (min 1 η) (lt_min zero_lt_one hηPos)
  refine ⟨N₀, fun k hk => ?_⟩
  have hOutLt : (φ k).rOut < min 1 η := by
    have h1 := hN₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (φ k).rOut_pos] at h1; exact h1
  have hOut1 : (φ k).rOut < 1 := hOutLt.trans_le (min_le_left _ _)
  have hOutη : (φ k).rOut < η := hOutLt.trans_le (min_le_right _ _)
  have hSubMoll (z : ℝ × ℝ) : prodMollify (φ k) h z - prodMollify (φ k) g z = prodMollify (φ k) (h - g) z := by
    unfold prodMollify MeasureTheory.convolution
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.sub_apply]
    have h1 : Integrable (fun t : ℝ × ℝ => (φ k).normed volume t * h (z - t)) volume :=
      (φ k).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ k).continuous_normed (hh.locallyIntegrable one_le_two) z
    have h2 : Integrable (fun t : ℝ × ℝ => (φ k).normed volume t * g (z - t)) volume :=
      (φ k).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ k).continuous_normed (hgLp.locallyIntegrable one_le_two) z
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hTerm1 := (prodMollify_L2_contraction (φ k) (hh.sub hgLp)).2.trans hgDiffSq
  have hTerm2 : (∫ z : ℝ × ℝ, (prodMollify (φ k) g z - g z) ^ 2) ≤ ε / 12 := by
    have hZeroOut (z : ℝ × ℝ) (hz : z ∉ Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1)) :
        prodMollify (φ k) g z - g z = 0 := by
      have hDistG : R₁ + 1 < ‖z‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have hgZero (w : ℝ × ℝ) (hw : w ∈ Metric.ball z (φ k).rOut) : g w = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hwS => ?_
        have h1 : ‖w‖ < R_g := by simpa only [Metric.mem_ball, dist_zero_right] using hRg hwS
        have h2 : ‖w - z‖ < (φ k).rOut := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
        have h3 : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
          calc ‖z‖ = ‖w + (z - w)‖ := by rw [add_sub_cancel]
            _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le w (z - w)
            _ = ‖w‖ + ‖w - z‖ := by rw [norm_sub_rev]
        dsimp only [R₁] at hDistG
        linarith only [h1, h2, h3, hOut1, hDistG, le_max_left R_g 0]
      have hGz : g z = 0 := hgZero z (Metric.mem_ball_self (φ k).rOut_pos)
      have hMz : prodMollify (φ k) g z = 0 := by
        unfold prodMollify
        rw [(φ k).normed_convolution_eq_right (g := g) (fun w hw => by rw [hgZero w hw, hGz]), hGz]
      rw [hMz, hGz, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hZeroOut z hz, zero_pow two_ne_zero]]
    have hPt (z : ℝ × ℝ) : (prodMollify (φ k) g z - g z) ^ 2 ≤ ε / (12 * V) := by
      have hDist : dist (prodMollify (φ k) g z) (g z) ≤ Real.sqrt (ε / (12 * V)) := by
        unfold prodMollify
        exact (φ k).dist_normed_convolution_le hgCont.aestronglyMeasurable fun w hw => by
          have hwLt : dist w z < η := (Metric.mem_ball.mp hw).trans hOutη
          exact (hη hwLt).le
      rw [Real.dist_eq] at hDist
      calc (prodMollify (φ k) g z - g z) ^ 2 = |prodMollify (φ k) g z - g z| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (ε / (12 * V))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDist 2
        _ = ε / (12 * V) := Real.sq_sqrt (by positivity)
    have hIntDiff : IntegrableOn (fun z => (prodMollify (φ k) g z - g z) ^ 2) (Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1)) :=
      (((prodMollify_L2_contraction (φ k) hgLp).1.sub hgLp).integrable_sq).integrableOn
    refine (setIntegral_mono_on hIntDiff (integrableOn_const hVolFin.ne) measurableSet_closedBall fun z _ => hPt z).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    dsimp only [V]
    nlinarith only [hε, measureReal_nonneg (μ := volume) (s := Metric.closedBall (0 : ℝ × ℝ) (R₁ + 1))]
  have hPt3 (z : ℝ × ℝ) : (prodMollify (φ k) h z - h z) ^ 2 ≤
      3 * (((prodMollify (φ k) (h - g) z) ^ 2 + (prodMollify (φ k) g z - g z) ^ 2) + (h z - g z) ^ 2) := by
    have hSplit : prodMollify (φ k) h z - h z =
        prodMollify (φ k) (h - g) z + (prodMollify (φ k) g z - g z) - (h z - g z) := by
      rw [← hSubMoll z]; ring
    rw [hSplit]
    nlinarith only [sq_nonneg (prodMollify (φ k) (h - g) z - (prodMollify (φ k) g z - g z)),
      sq_nonneg (prodMollify (φ k) (h - g) z + (h z - g z)),
      sq_nonneg ((prodMollify (φ k) g z - g z) + (h z - g z))]
  have hI0 : Integrable (fun z : ℝ × ℝ => (prodMollify (φ k) h z - h z) ^ 2) volume :=
    ((prodMollify_L2_contraction (φ k) hh).1.sub hh).integrable_sq
  have hI1 : Integrable (fun z : ℝ × ℝ => (prodMollify (φ k) (h - g) z) ^ 2) volume :=
    (prodMollify_L2_contraction (φ k) (hh.sub hgLp)).1.integrable_sq
  have hI2 : Integrable (fun z : ℝ × ℝ => (prodMollify (φ k) g z - g z) ^ 2) volume :=
    ((prodMollify_L2_contraction (φ k) hgLp).1.sub hgLp).integrable_sq
  have hI3 : Integrable (fun z : ℝ × ℝ => (h z - g z) ^ 2) volume := (hh.sub hgLp).integrable_sq
  have hSumLe : (∫ z : ℝ × ℝ, (prodMollify (φ k) h z - h z) ^ 2) ≤ 3 * (ε / 12 + ε / 12 + ε / 12) := by
    have hI12 : Integrable (fun z : ℝ × ℝ => (prodMollify (φ k) (h - g) z) ^ 2 + (prodMollify (φ k) g z - g z) ^ 2) volume := hI1.add hI2
    have hI123 : Integrable (fun z : ℝ × ℝ => ((prodMollify (φ k) (h - g) z) ^ 2 + (prodMollify (φ k) g z - g z) ^ 2) + (h z - g z) ^ 2) volume := hI12.add hI3
    refine (integral_mono hI0 (hI123.const_mul 3) hPt3).trans ?_
    rw [integral_const_mul, integral_add hI12 hI3, integral_add hI1 hI2]
    linarith only [hTerm1, hTerm2, hgDiffSq]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith only [hSumLe, hε]

/-- Mollification commutes with weak partial derivatives: if `(w, gt, gy)` are in `L²` on `B = ball p₀ R`
with `closedBall p₀ R ⊆ Ω` and satisfy the weak partial derivative identities on `Ω`, then for any
`ContDiffBump (0 : ℝ × ℝ)` with `φ.rOut < δ`, `prodMollify φ (B.indicator w)` is `C^∞` globally and has
Fréchet derivative `(prodMollify φ (B.indicator gt) q) • fst + (prodMollify φ (B.indicator gy) q) • snd`
at every `q ∈ ball p₀ (R - δ)`. -/
lemma weak_mollify_fderiv {Ω : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {R δ : ℝ}
    (hδ : 0 < δ) (hδR : δ < R) (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    {w gt gy : ℝ × ℝ → ℝ}
    (hwLp : MemLp w 2 (volume.restrict (Metric.ball p₀ R)))
    (hgtLp : MemLp gt 2 (volume.restrict (Metric.ball p₀ R)))
    (hgyLp : MemLp gy 2 (volume.restrict (Metric.ball p₀ R)))
    (hWeakDt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, gt p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p (1, 0)))
    (hWeakDy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, gy p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p (0, 1)))
    (φ : ContDiffBump (0 : ℝ × ℝ)) (hφδ : φ.rOut < δ) :
    let B := Metric.ball p₀ R
    let w₀ := B.indicator w
    let gt₀ := B.indicator gt
    let gy₀ := B.indicator gy
    ContDiff ℝ (⊤ : ℕ∞) (prodMollify φ w₀) ∧
    ∀ q ∈ Metric.ball p₀ (R - δ),
      HasFDerivAt (prodMollify φ w₀)
        (prodMollify φ gt₀ q • ContinuousLinearMap.fst ℝ ℝ ℝ +
          prodMollify φ gy₀ q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  intro B w₀ gt₀ gy₀
  have hw₀Lp : MemLp w₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hwLp
  have hgt₀Lp : MemLp gt₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgtLp
  have hgy₀Lp : MemLp gy₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgyLp
  let ρ : ℝ × ℝ → ℝ := φ.normed volume
  have hρSmooth : ContDiff ℝ (⊤ : ℕ∞) ρ := φ.contDiff_normed
  have hρSupp : HasCompactSupport ρ := φ.hasCompactSupport_normed
  refine ⟨hρSupp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρSmooth
    (hw₀Lp.locallyIntegrable one_le_two), fun q hq => ?_⟩
  have hdW := hρSupp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hρSmooth.of_le (WithTop.coe_le_coe.mpr le_top)) (hw₀Lp.locallyIntegrable one_le_two) q
  let dW := (fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ), volume] w₀) q
  let ψ : ℝ × ℝ → ℝ := fun ζ => ρ (q - ζ)
  have hψSmooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hρSmooth.comp (contDiff_const.sub contDiff_id)
  have hψClos : tsupport ψ ⊆ Metric.closedBall q φ.rOut := by
    refine closure_minimal (fun ζ hζ => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have hMem : q - ζ ∈ tsupport ρ := subset_tsupport ρ hζ
    rwa [φ.tsupport_normed_eq (μ := volume), Metric.mem_closedBall, dist_zero_right] at hMem
  have hψSubB : tsupport ψ ⊆ B := hψClos.trans fun ζ hζ => by
    rw [Metric.mem_ball] at hq ⊢; rw [Metric.mem_closedBall] at hζ
    calc dist ζ p₀ ≤ dist ζ q + dist q p₀ := dist_triangle ζ q p₀
      _ < φ.rOut + (R - δ) := add_lt_add_of_le_of_lt hζ hq
      _ < R := by linarith only [hφδ]
  have hψSubΩ : tsupport ψ ⊆ Ω := hψSubB.trans (Metric.ball_subset_closedBall.trans hClosSub)
  have hψSupp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q φ.rOut) ((subset_tsupport ψ).trans hψClos)
  have hDerivVal (v : ℝ × ℝ) : dW v = -(∫ ζ : ℝ × ℝ, w₀ ζ * fderiv ℝ ψ ζ v) := by
    have hSuppF : HasCompactSupport (fderiv ℝ ρ) := hρSupp.fderiv ℝ
    have hContF : Continuous (fderiv ℝ ρ) := hρSmooth.continuous_fderiv (by simp)
    obtain ⟨BF, hBF⟩ := (hSuppF.isCompact.image hContF.norm).bddAbove
    let Bf := max BF 0
    have hBfNN : 0 ≤ Bf := le_max_right BF 0
    have hFBd (t : ℝ × ℝ) : ‖fderiv ℝ ρ t‖ ≤ Bf := by
      by_cases ht : t ∈ tsupport (fderiv ℝ ρ)
      · exact (hBF ⟨t, ht, rfl⟩).trans (le_max_left BF 0)
      · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]; exact hBfNN
    have hShiftLp : MemLp (fun t : ℝ × ℝ => w₀ (q - t)) 2 volume :=
      hw₀Lp.comp_measurePreserving (Measure.measurePreserving_sub_left volume q)
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) φ.rOut)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_closedBall_lt_top⟩
    have hDom : Integrable (fun t : ℝ × ℝ => Bf * (Metric.closedBall (0 : ℝ × ℝ) φ.rOut).indicator (fun s => ‖w₀ (q - s)‖) t) volume :=
      ((integrable_indicator_iff measurableSet_closedBall).mpr ((hShiftLp.restrict _).integrable one_le_two).norm).const_mul Bf
    have hIntConv : Integrable (fun t : ℝ × ℝ => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ ρ t) (w₀ (q - t))) volume := by
      have hFunEq : (fun t : ℝ × ℝ => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ ρ t) (w₀ (q - t))) =
          fun t : ℝ × ℝ => w₀ (q - t) • fderiv ℝ ρ t := funext fun t => ContinuousLinearMap.ext fun s => by
        simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
      rw [hFunEq]
      refine Integrable.mono' hDom (hShiftLp.aestronglyMeasurable.smul hContF.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, mul_comm]
      by_cases ht : t ∈ Metric.closedBall (0 : ℝ × ℝ) φ.rOut
      · rw [Set.indicator_of_mem ht]; exact mul_le_mul_of_nonneg_right (hFBd t) (norm_nonneg _)
      · rw [Set.indicator_of_notMem ht, mul_zero]
        have hNot : t ∉ tsupport (fderiv ℝ ρ) := fun h => by
          have h1 : t ∈ tsupport ρ := tsupport_fderiv_subset ℝ h
          rw [φ.tsupport_normed_eq (μ := volume)] at h1; exact ht h1
        simp [image_eq_zero_of_notMem_tsupport hNot]
    have hEval := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hIntConv
    dsimp only [dW]; rw [convolution_def]
    change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t : ℝ × ℝ, ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ ρ t) (w₀ (q - t))) = _
    rw [← hEval]
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℝ × ℝ => fderiv ℝ ρ t v * w₀ (q - t)) volume q]
    simp only [sub_sub_cancel]; rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    have hChain : fderiv ℝ ψ ζ v = -(fderiv ℝ ρ (q - ζ) v) := by
      have h1 : HasFDerivAt (fun s : ℝ × ℝ => q - s) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) ζ := by
        simpa only [zero_sub,Pi.sub_def,id_eq] using (hasFDerivAt_const q ζ).sub (hasFDerivAt_id (𝕜 := ℝ) ζ)
      have h2 := ((hρSmooth.differentiable (by simp) (q - ζ)).hasFDerivAt.comp ζ h1).fderiv
      change fderiv ℝ ψ ζ = (fderiv ℝ ρ (q - ζ)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) at h2
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply, map_neg]
    dsimp only; rw [hChain]; ring
  have hDW1 : dW (1, 0) = prodMollify φ gt₀ q := by
    rw [hDerivVal (1, 0)]
    have hEqW : (∫ ζ : ℝ × ℝ, w₀ ζ * fderiv ℝ ψ ζ (1, 0)) = ∫ ζ : ℝ × ℝ, w ζ * fderiv ℝ ψ ζ (1, 0) :=
      integral_congr_ae (Eventually.of_forall fun ζ => by
        by_cases hζ : ζ ∈ B
        · dsimp only [w₀]; rw [Set.indicator_of_mem hζ]
        · have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hψSubB (tsupport_fderiv_subset ℝ h))
          simp [h0])
    rw [hEqW, ← hWeakDt ψ hψSmooth hψSupp hψSubΩ]
    have hEqG : (∫ ζ : ℝ × ℝ, gt ζ * ψ ζ) = ∫ ζ : ℝ × ℝ, gt₀ ζ * ψ ζ :=
      integral_congr_ae (Eventually.of_forall fun ζ => by
        by_cases hζ : ζ ∈ B
        · dsimp only [gt₀]; rw [Set.indicator_of_mem hζ]
        · have h0 : ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hψSubB h)
          simp [h0])
    rw [hEqG]; unfold prodMollify MeasureTheory.convolution
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℝ × ℝ => ρ t * gt₀ (q - t)) volume q]
    simp only [sub_sub_cancel]
    exact integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only [ψ]; ring)
  have hDW2 : dW (0, 1) = prodMollify φ gy₀ q := by
    rw [hDerivVal (0, 1)]
    have hEqW : (∫ ζ : ℝ × ℝ, w₀ ζ * fderiv ℝ ψ ζ (0, 1)) = ∫ ζ : ℝ × ℝ, w ζ * fderiv ℝ ψ ζ (0, 1) :=
      integral_congr_ae (Eventually.of_forall fun ζ => by
        by_cases hζ : ζ ∈ B
        · dsimp only [w₀]; rw [Set.indicator_of_mem hζ]
        · have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hψSubB (tsupport_fderiv_subset ℝ h))
          simp [h0])
    rw [hEqW, ← hWeakDy ψ hψSmooth hψSupp hψSubΩ]
    have hEqG : (∫ ζ : ℝ × ℝ, gy ζ * ψ ζ) = ∫ ζ : ℝ × ℝ, gy₀ ζ * ψ ζ :=
      integral_congr_ae (Eventually.of_forall fun ζ => by
        by_cases hζ : ζ ∈ B
        · dsimp only [gy₀]; rw [Set.indicator_of_mem hζ]
        · have h0 : ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hψSubB h)
          simp [h0])
    rw [hEqG]; unfold prodMollify MeasureTheory.convolution
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℝ × ℝ => ρ t * gy₀ (q - t)) volume q]
    simp only [sub_sub_cancel]
    exact integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only [ψ]; ring)
  have hLMEq : dW = prodMollify φ gt₀ q • ContinuousLinearMap.fst ℝ ℝ ℝ +
      prodMollify φ gy₀ q • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    have hVec : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hVec, map_add, map_smul, map_smul, hDW1, hDW2]
    simp [smul_eq_mul, mul_comm]
  exact hLMEq ▸ hdW

/-- **Uniform `L²` Difference-Quotient Bound**: if `G` is continuous on open `Ω ⊇ closedBall p₀ (4 * R)`
with weak `L²` partials `(v, g_y)`, then for `e ∈ {(1, 0), (0, 1)}` and `0 < h ≤ R / 2`,
`∫_{ball p₀ (3 R)} ((G (p + h • e) - G p) / h)² ≤ ∫_{ball p₀ (4 R)} g_e²`. -/
lemma weak_diffQuotient_L2_bound {Ω : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {R h : ℝ}
    (hR : 0 < R) (hhPos : 0 < h) (hhLe : h ≤ R / 2)
    (hClosSub : Metric.closedBall p₀ (4 * R) ⊆ Ω)
    {G v g_y : ℝ × ℝ → ℝ} (hGCont : ContinuousOn G Ω)
    (hvLp : MemLp v 2 (volume.restrict (Metric.ball p₀ (4 * R))))
    (hgyLp : MemLp g_y 2 (volume.restrict (Metric.ball p₀ (4 * R))))
    (hWeakDt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, v p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (1, 0)))
    (hWeakDy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (0, 1)))
    {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1)) :
    let g_e : ℝ × ℝ → ℝ := if e = (1, 0) then v else g_y
    (∫ p in Metric.ball p₀ (3 * R), ((G (p + h • e) - G p) / h) ^ 2) ≤
      ∫ p in Metric.ball p₀ (4 * R), (g_e p) ^ 2 := by
  intro g_e
  let B4 := Metric.ball p₀ (4 * R)
  let G₀ := B4.indicator G
  let v₀ := B4.indicator v
  let gy₀ := B4.indicator g_y
  let ge₀ := B4.indicator g_e
  have hgeLp : MemLp g_e 2 (volume.restrict B4) := by
    dsimp only [g_e]; split_ifs <;> assumption
  have hGLp : MemLp G 2 (volume.restrict B4) := by
    haveI : IsFiniteMeasure (volume.restrict B4) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ (4 * R)).image_of_continuousOn (hGCont.mono hClosSub).norm).bddAbove
    refine MemLp.of_bound (((hGCont.mono hClosSub).aestronglyMeasurable measurableSet_closedBall).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)) (max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
    exact (hM ⟨q, Metric.ball_subset_closedBall hq, rfl⟩).trans (le_max_left M 0)
  have hge₀Lp : MemLp ge₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgeLp
  have heNorm : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp [Prod.norm_def]
  -- Mollifier sequence `φ_k` with `rOut = R / (4 * (k + 2)) < R / 4`:
  let φ (k : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
    ⟨R / (8 * ((k + 2 : ℕ) : ℝ)), R / (4 * ((k + 2 : ℕ) : ℝ)), by positivity,
      by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hR, (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]⟩
  have hφRad (k : ℕ) : (φ k).rOut < R / 4 := by
    change R / (4 * ((k + 2 : ℕ) : ℝ)) < R / 4
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have hk2 : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
    nlinarith only [hR, hk2]
  -- For each `k`, `G_k := prodMollify (φ k) G₀` satisfies `∫_{B(p₀, 3R)} ((G_k(p+he)-G_k(p))/h)² ≤ ∫_{B4} g_e²`!
  have hBoundK (k : ℕ) :
      (∫ p in Metric.ball p₀ (3 * R), ((prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p) / h) ^ 2) ≤
        ∫ p in B4, (g_e p) ^ 2 := by
    obtain ⟨hGkCD, hGkFD⟩ := weak_mollify_fderiv (show 0 < R / 4 by positivity) (by linarith only [hR])
      hClosSub hGLp hvLp hgyLp hWeakDt hWeakDy (φ k) (hφRad k)
    have hGeEq (q : ℝ × ℝ) (hq : q ∈ Metric.ball p₀ (4 * R - R / 4)) :
        fderiv ℝ (prodMollify (φ k) G₀) q e = prodMollify (φ k) ge₀ q := by
      rw [(hGkFD q hq).fderiv]
      rcases he with rfl | rfl
      · simp [g_e, ge₀, B4]
      · simp [g_e, ge₀, B4]
    -- Pointwise 1D FTC + Cauchy–Schwarz for `p ∈ ball p₀ (3 * R)`:
    have hPt (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3 * R)) :
        ((prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p) / h) ^ 2 ≤
          h⁻¹ * ∫ s in Ioo (0 : ℝ) h, (prodMollify (φ k) ge₀ (p + s • e)) ^ 2 := by
      have hLineIn (s : ℝ) (hs : s ∈ Icc 0 h) : p + s • e ∈ Metric.ball p₀ (4 * R - R / 4) := by
        rw [Metric.mem_ball] at hp ⊢
        calc dist (p + s • e) p₀ ≤ dist (p + s • e) p + dist p p₀ := dist_triangle _ _ _
          _ < s + 3 * R := add_lt_add_of_le_of_lt (by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, heNorm, mul_one]) hp
          _ ≤ 4 * R - R / 4 := by linarith only [hs.2, hhLe, hR]
      have hContGe : Continuous (prodMollify (φ k) ge₀) :=
        (φ k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
          (φ k).continuous_normed (hge₀Lp.locallyIntegrable one_le_two)
      have hFTC : prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p =
          ∫ s in (0 : ℝ)..h, prodMollify (φ k) ge₀ (p + s • e) := by
        symm
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => prodMollify (φ k) G₀ (p + s • e))
          (fun s hs => ?_) ?_).trans (by simp)
        · rw [Set.uIcc_of_le hhPos.le] at hs
          have h1 : HasDerivAt (fun r : ℝ => p + r • e) e s := by
            simpa only [zero_add,one_smul,Pi.add_def,id_eq] using (hasDerivAt_const s p).add ((hasDerivAt_id s).smul_const e)
          have h2 := ((hGkCD.differentiable (by simp) (p + s • e)).hasFDerivAt.comp_hasDerivAt s h1)
          rwa [← hGeEq (p + s • e) (hLineIn s hs)]
        · exact (hContGe.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 h
      rw [hFTC, intervalIntegral.integral_of_le hhPos.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      -- Cauchy–Schwarz `(∫_{Ioo 0 h} f)² ≤ h * ∫_{Ioo 0 h} f²`:
      let f_s (s : ℝ) : ℝ := prodMollify (φ k) ge₀ (p + s • e)
      let avg : ℝ := h⁻¹ * ∫ s in Ioo (0 : ℝ) h, f_s s
      have hIf : IntegrableOn f_s (Ioo 0 h) :=
        ((hContGe.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hIf2 : IntegrableOn (fun s => (f_s s) ^ 2) (Ioo 0 h) :=
        ((((hContGe.comp (continuous_const.add (continuous_id.smul continuous_const))).pow 2).continuousOn).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hVol : volume.real (Ioo (0 : ℝ) h) = h := by
        rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hhPos.le]
      have hVar : 0 ≤ ∫ s in Ioo (0 : ℝ) h, (f_s s - avg) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
      have hExp : (fun s => (f_s s - avg) ^ 2) = fun s => ((f_s s) ^ 2 - (2 * avg) * f_s s) + avg ^ 2 :=
        funext fun s => by ring
      have hIfSub : IntegrableOn (fun s => (f_s s) ^ 2 - (2 * avg) * f_s s) (Ioo 0 h) := hIf2.sub (hIf.const_mul _)
      rw [hExp, integral_add hIfSub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
        integral_sub hIf2 (hIf.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul, hVol] at hVar
      have hAvgMul : avg * h = ∫ s in Ioo (0 : ℝ) h, f_s s := by
        dsimp only [avg]; field_simp [hhPos.ne']
      have hSqLe : avg ^ 2 * h ≤ ∫ s in Ioo (0 : ℝ) h, (f_s s) ^ 2 := by
        have h1 : (2 * avg) * (∫ s in Ioo (0 : ℝ) h, f_s s) = 2 * avg ^ 2 * h := by rw [← hAvgMul]; ring
        linarith only [hVar, h1]
      rw [show ((∫ s in Ioo (0 : ℝ) h, f_s s) / h) = avg by dsimp only [avg]; ring]
      exact (le_inv_mul_iff₀ hhPos).mpr (by linarith only [hSqLe])
    have hContGk : Continuous (prodMollify (φ k) G₀) := hGkCD.continuous
    have hContGe : Continuous (prodMollify (φ k) ge₀) :=
      (φ k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ k).continuous_normed (hge₀Lp.locallyIntegrable one_le_two)
    have hIntLHS : IntegrableOn (fun p => ((prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p) / h) ^ 2)
        (Metric.ball p₀ (3 * R)) :=
      (((((hContGk.comp (continuous_id.add continuous_const)).sub hContGk).div_const h).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall p₀ (3 * R))).mono_set Metric.ball_subset_closedBall
    have hIntProd : Integrable (fun q : (ℝ × ℝ) × ℝ => (prodMollify (φ k) ge₀ (q.1 + q.2 • e)) ^ 2)
        ((volume.restrict (Metric.ball p₀ (3 * R))).prod (volume.restrict (Ioo (0 : ℝ) h))) := by
      have hC : Continuous (fun q : (ℝ × ℝ) × ℝ => (prodMollify (φ k) ge₀ (q.1 + q.2 • e)) ^ 2) :=
        (hContGe.comp (continuous_fst.add (continuous_snd.smul continuous_const))).pow 2
      have hComp : IsCompact (Metric.closedBall p₀ (3 * R) ×ˢ Icc (0 : ℝ) h) :=
        (isCompact_closedBall p₀ (3 * R)).prod isCompact_Icc
      have hOn : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => (prodMollify (φ k) ge₀ (q.1 + q.2 • e)) ^ 2)
          (Metric.ball p₀ (3 * R) ×ˢ Ioo (0 : ℝ) h) volume :=
        (hC.continuousOn.integrableOn_compact hComp).mono_set
          (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
      unfold IntegrableOn at hOn
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hOn
    have hIntRHS : IntegrableOn (fun p => h⁻¹ * ∫ s in Ioo (0 : ℝ) h, (prodMollify (φ k) ge₀ (p + s • e)) ^ 2)
        (Metric.ball p₀ (3 * R)) := hIntProd.integral_prod_left.const_mul h⁻¹
    have hMono := setIntegral_mono_on hIntLHS hIntRHS measurableSet_ball hPt
    rw [integral_const_mul, ← integral_prod _ hIntProd, integral_prod_symm _ hIntProd] at hMono
    have hSliceLe (s : ℝ) : (∫ p in Metric.ball p₀ (3 * R), (prodMollify (φ k) ge₀ (p + s • e)) ^ 2) ≤
        ∫ p in B4, (g_e p) ^ 2 := by
      have hShift : (∫ p in Metric.ball p₀ (3 * R), (prodMollify (φ k) ge₀ (p + s • e)) ^ 2) ≤
          ∫ p : ℝ × ℝ, (prodMollify (φ k) ge₀ (p + s • e)) ^ 2 := by
        have hIAll : Integrable (fun p : ℝ × ℝ => (prodMollify (φ k) ge₀ (p + s • e)) ^ 2) volume :=
          (prodMollify_L2_contraction (φ k) hge₀Lp).1.integrable_sq.comp_add_right (s • e)
        exact setIntegral_le_integral hIAll (Eventually.of_forall fun _ => sq_nonneg _)
      have hTr : (∫ p : ℝ × ℝ, (prodMollify (φ k) ge₀ (p + s • e)) ^ 2) = ∫ p : ℝ × ℝ, (prodMollify (φ k) ge₀ p) ^ 2 :=
        MeasureTheory.integral_add_right_eq_self (fun p => (prodMollify (φ k) ge₀ p) ^ 2) (s • e)
      rw [hTr] at hShift
      refine hShift.trans ((prodMollify_L2_contraction (φ k) hge₀Lp).2.trans_eq ?_)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        dsimp only [ge₀]; rw [Set.indicator_of_notMem hp, zero_pow two_ne_zero]]
      exact setIntegral_congr_fun measurableSet_ball fun p hp => by dsimp only [ge₀]; rw [Set.indicator_of_mem hp]
    have hOuterLe : (∫ s in Ioo (0 : ℝ) h, ∫ p in Metric.ball p₀ (3 * R), (prodMollify (φ k) ge₀ (p + s • e)) ^ 2) ≤
        h * ∫ p in B4, (g_e p) ^ 2 := by
      have hI := setIntegral_mono_on hIntProd.integral_prod_right
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun s _ => hSliceLe s
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hhPos.le] at hI
      exact hI
    calc (∫ p in Metric.ball p₀ (3 * R), ((prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p) / h) ^ 2)
        ≤ h⁻¹ * (h * ∫ p in B4, (g_e p) ^ 2) := hMono.trans (mul_le_mul_of_nonneg_left hOuterLe (inv_nonneg.mpr hhPos.le))
      _ = ∫ p in B4, (g_e p) ^ 2 := by field_simp [hhPos.ne']
  -- Pass `k → ∞`: `prodMollify (φ k) G₀ → G` uniformly on `closedBall p₀ (3.5 * R)`!
  have hUnif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ q ∈ Metric.closedBall p₀ (3.5 * R),
      |prodMollify (φ k) G₀ q - G q| ≤ ε := by
    intro ε hε
    have hUC := (isCompact_closedBall p₀ (4 * R)).uniformContinuousOn_of_continuous (hGCont.mono hClosSub)
    obtain ⟨δ, hδPos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (R / (4 * min δ (R / 4)))
    refine ⟨N, fun k hk q hq => ?_⟩
    have hOutLt : (φ k).rOut < min δ (R / 4) := by
      change R / (4 * ((k + 2 : ℕ) : ℝ)) < min δ (R / 4)
      have hMinPos : 0 < min δ (R / 4) := lt_min hδPos (by positivity)
      have h1 : R < (N : ℝ) * (4 * min δ (R / 4)) := (div_lt_iff₀ (by positivity)).mp hN
      have h2 : (N : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < k + 2)
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [h1, h2, hMinPos]
    have hqInB4 : q ∈ B4 := Metric.closedBall_subset_ball (by linarith only [hR]) hq
    have hDist := (φ k).dist_normed_convolution_le (μ := volume) (g := G₀) (x₀ := q) (ε := ε)
      ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hGLp).aestronglyMeasurable
      fun w hw => by
        have hwInB4 : w ∈ B4 := by
          rw [Metric.mem_ball] at hw ⊢; rw [Metric.mem_closedBall] at hq
          calc dist w p₀ ≤ dist w q + dist q p₀ := dist_triangle _ _ _
            _ < (φ k).rOut + 3.5 * R := add_lt_add_of_lt_of_le hw hq
            _ < 4 * R := by linarith only [hOutLt.trans_le (min_le_right _ _), hR]
        dsimp only [G₀]; rw [Set.indicator_of_mem hwInB4, Set.indicator_of_mem hqInB4]
        exact (hδ w (Metric.ball_subset_closedBall hwInB4) q (Metric.ball_subset_closedBall hqInB4)
          ((Metric.mem_ball.mp hw).trans (hOutLt.trans_le (min_le_left _ _)))).le
    dsimp only [prodMollify, G₀] at hDist ⊢
    rw [Set.indicator_of_mem hqInB4, Real.dist_eq] at hDist
    exact hDist
  -- Deduce `∫_{ball p₀ (3 R)} ((G_k(p+he)-G_k(p))/h)² → ∫_{ball p₀ (3 R)} ((G(p+he)-G(p))/h)²`!
  have hLimLHS : Tendsto (fun k => ∫ p in Metric.ball p₀ (3 * R),
      ((prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p) / h) ^ 2)
      atTop (𝓝 (∫ p in Metric.ball p₀ (3 * R), ((G (p + h • e) - G p) / h) ^ 2)) := by
    have hShiftIn (p : ℝ × ℝ) (hp : p ∈ Metric.closedBall p₀ (3 * R)) :
        p + h • e ∈ Metric.closedBall p₀ (3.5 * R) := by
      rw [Metric.mem_closedBall] at hp ⊢
      calc dist (p + h • e) p₀ ≤ dist (p + h • e) p + dist p p₀ := dist_triangle _ _ _
        _ ≤ h + 3 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hhPos.le, heNorm, mul_one]) hp
        _ ≤ 3.5 * R := by linarith only [hhLe, hR]
    have hGCont35 : ContinuousOn G (Metric.closedBall p₀ (3.5 * R)) :=
      hGCont.mono ((Metric.closedBall_subset_closedBall (by linarith only [hR])).trans hClosSub)
    obtain ⟨MG, hMG⟩ := ((isCompact_closedBall p₀ (3.5 * R)).image_of_continuousOn hGCont35.norm).bddAbove
    let M0 : ℝ := max MG 0 + 1
    have hM0Pos : 0 < M0 := by dsimp only [M0]; linarith only [le_max_right MG 0]
    have hIntLim : IntegrableOn (fun p => ((G (p + h • e) - G p) / h) ^ 2) (Metric.ball p₀ (3 * R)) :=
      ((((((hGCont35.comp (continuousOn_id.add continuousOn_const) hShiftIn).sub
        (hGCont35.mono (Metric.closedBall_subset_closedBall (by linarith only [hR])))).div_const h).pow 2)).integrableOn_compact
        (isCompact_closedBall p₀ (3 * R))).mono_set Metric.ball_subset_closedBall
    rw [Metric.tendsto_atTop]
    intro ε hε
    let V3 := volume.real (Metric.ball p₀ (3 * R)) + 1
    have hV3Pos : 0 < V3 := by dsimp only [V3]; linarith only [measureReal_nonneg (μ := volume) (s := Metric.ball p₀ (3 * R))]
    let η := min 1 (ε * h ^ 2 / (24 * (M0 + 1) * V3))
    have hηPos : 0 < η := lt_min zero_lt_one (by positivity)
    obtain ⟨N, hN⟩ := hUnif η hηPos
    refine ⟨N, fun k hk => ?_⟩
    have hContGk : Continuous (prodMollify (φ k) G₀) :=
      (φ k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ k).continuous_normed (((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hGLp).locallyIntegrable one_le_two)
    have hIntK : IntegrableOn (fun p => ((prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p) / h) ^ 2)
        (Metric.ball p₀ (3 * R)) :=
      (((((hContGk.comp (continuous_id.add continuous_const)).sub hContGk).div_const h).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall p₀ (3 * R))).mono_set Metric.ball_subset_closedBall
    rw [Real.dist_eq, ← integral_sub hIntK hIntLim, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
    have hPtDiff (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3 * R)) :
        ‖((prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p) / h) ^ 2 -
          ((G (p + h • e) - G p) / h) ^ 2‖ ≤ ε / (2 * V3) := by
      have hp3 : p ∈ Metric.closedBall p₀ (3 * R) := Metric.ball_subset_closedBall hp
      have hp35 : p ∈ Metric.closedBall p₀ (3.5 * R) := Metric.closedBall_subset_closedBall (by linarith only [hR]) hp3
      have hps35 : p + h • e ∈ Metric.closedBall p₀ (3.5 * R) := hShiftIn p hp3
      have hd1 := hN k hk (p + h • e) hps35
      have hd2 := hN k hk p hp35
      have hGp : |G p| ≤ M0 := (hMG ⟨p, hp35, rfl⟩).trans (by dsimp only [M0]; linarith only [le_max_left MG 0])
      have hGps : |G (p + h • e)| ≤ M0 := (hMG ⟨p + h • e, hps35, rfl⟩).trans (by dsimp only [M0]; linarith only [le_max_left MG 0])
      let a := (prodMollify (φ k) G₀ (p + h • e) - prodMollify (φ k) G₀ p) / h
      let b := (G (p + h • e) - G p) / h
      have hDiff : |a - b| ≤ 2 * η / h := by
        have hEq : a - b = ((prodMollify (φ k) G₀ (p + h • e) - G (p + h • e)) -
            (prodMollify (φ k) G₀ p - G p)) / h := by dsimp only [a, b]; ring
        rw [hEq, abs_div, abs_of_pos hhPos]
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith only [hd1, hd2])) hhPos.le
      have hSum : |a + b| ≤ 6 * (M0 + 1) / h := by
        have hEq : a + b = ((prodMollify (φ k) G₀ (p + h • e) - G (p + h • e)) -
            (prodMollify (φ k) G₀ p - G p) + 2 * G (p + h • e) - 2 * G p) / h := by dsimp only [a, b]; ring
        rw [hEq, abs_div, abs_of_pos hhPos]
        refine div_le_div_of_nonneg_right ?_ hhPos.le
        have hη1 : η ≤ 1 := min_le_left _ _
        have hB1 : |(prodMollify (φ k) G₀ (p + h • e) - G (p + h • e)) - (prodMollify (φ k) G₀ p - G p)| ≤ 2 :=
          (abs_sub _ _).trans (by linarith only [hd1, hd2, hη1])
        have hB2 : |2 * G (p + h • e) - 2 * G p| ≤ 4 * M0 := by
          have := abs_sub (2 * G (p + h • e)) (2 * G p)
          rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos] at this; linarith only [this, hGps, hGp]
        have hEq2 : (prodMollify (φ k) G₀ (p + h • e) - G (p + h • e)) - (prodMollify (φ k) G₀ p - G p) +
            2 * G (p + h • e) - 2 * G p =
            ((prodMollify (φ k) G₀ (p + h • e) - G (p + h • e)) - (prodMollify (φ k) G₀ p - G p)) +
            (2 * G (p + h • e) - 2 * G p) := by ring
        rw [hEq2]
        exact (abs_add_le _ _).trans (by linarith only [hB1, hB2, hM0Pos])
      rw [Real.norm_eq_abs, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
      calc |a - b| * |a + b| ≤ (2 * η / h) * (6 * (M0 + 1) / h) :=
            mul_le_mul hDiff hSum (abs_nonneg _) (by positivity)
        _ = 12 * (M0 + 1) / h ^ 2 * η := by ring
        _ ≤ 12 * (M0 + 1) / h ^ 2 * (ε * h ^ 2 / (24 * (M0 + 1) * V3)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / (2 * V3) := by field_simp [hhPos.ne', (by linarith only [hM0Pos] : M0 + 1 ≠ 0), hV3Pos.ne']; ring
    have hLe := setIntegral_mono_on (hIntK.sub hIntLim).norm
      (integrableOn_const MeasureTheory.measure_ball_lt_top.ne) measurableSet_ball hPtDiff
    rw [setIntegral_const, smul_eq_mul] at hLe
    have hLt : volume.real (Metric.ball p₀ (3 * R)) * (ε / (2 * V3)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; dsimp only [V3]
      nlinarith only [hε, measureReal_nonneg (μ := volume) (s := Metric.ball p₀ (3 * R))]
    exact hLe.trans_lt hLt
  exact le_of_tendsto hLimLHS (Eventually.of_forall hBoundK)

/-! ### Part 2: Weak Caccioppoli, Weak Annulus Poincaré, and Weak Widman Hole-Filling -/

set_option maxHeartbeats 400000 in
/-- Extending a homogeneous weak divergence-form PDE (`f₁ = f₂ = 0`) with merely bounded measurable
coefficient `|a| ≤ Lam` from `C^∞_c(Ω)` to `C¹_c(Ω)`. -/
lemma weak_pde_of_contDiff1_bdd {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Lam : ℝ} (hLam : 0 ≤ Lam) {a w g_t g_y : ℝ × ℝ → ℝ}
    (haMeas : AEStronglyMeasurable a (volume.restrict Ω))
    (haBd : ∀ᵐ p ∂volume.restrict Ω, |a p| ≤ Lam)
    (hPDE : IsWeakDivEllipticRHS Ω a (fun _ => 0) (fun _ => 0) w g_t g_y)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hSupp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω) :
    (∫ p : ℝ × ℝ, (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1))) = 0 := by
  by_cases hNe : (tsupport ψ).Nonempty
  · have hCov : ∀ p ∈ tsupport ψ, ∃ r > 0, Metric.closedBall p (2 * r) ⊆ Ω := fun p hp => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ p (hSub hp)
      exact ⟨r / 4, by positivity, (Metric.closedBall_subset_ball (by linarith only [hr])).trans hsub⟩
    choose r_p hrpPos hrpSub using hCov
    let U_cov (p : tsupport ψ) : Set (ℝ × ℝ) := Metric.ball p.1 (r_p p.1 p.2)
    have hSubCov : tsupport ψ ⊆ ⋃ p : tsupport ψ, U_cov p :=
      fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrpPos p hp)⟩
    obtain ⟨S, hS⟩ := hSupp.elim_finite_subcover U_cov (fun _ => Metric.isOpen_ball) hSubCov
    have hSne : S.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hNe
      obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hS hp₀)
      exact ⟨q, hqS⟩
    obtain ⟨q₀, hq₀S, hq₀Min⟩ := S.exists_min_image (fun q => r_p q.1 q.2) hSne
    let r₀ : ℝ := r_p q₀.1 q₀.2
    have hr₀Pos : 0 < r₀ := hrpPos q₀.1 q₀.2
    let K : Set (ℝ × ℝ) := ⋃ q ∈ S, Metric.closedBall q.1 (2 * r_p q.1 q.2)
    have hKComp : IsCompact K := S.isCompact_biUnion fun q _ => isCompact_closedBall _ _
    have hKSubΩ : K ⊆ Ω := Set.iUnion₂_subset fun q _ => hrpSub q.1 q.2
    have hPadK : ∀ p ∈ tsupport ψ, Metric.closedBall p r₀ ⊆ K := fun p hp x hx => by
      obtain ⟨q, hqS, hpq⟩ := Set.mem_iUnion₂.mp (hS hp)
      refine Set.mem_iUnion₂.mpr ⟨q, hqS, ?_⟩
      rw [Metric.mem_closedBall] at hx ⊢
      have hDistPQ : dist p q.1 < r_p q.1 q.2 := Metric.mem_ball.mp hpq
      have hrLe : r₀ ≤ r_p q.1 q.2 := hq₀Min q hqS
      calc dist x q.1 ≤ dist x p + dist p q.1 := dist_triangle _ _ _
        _ ≤ r₀ + r_p q.1 q.2 := add_le_add hx hDistPQ.le
        _ ≤ 2 * r_p q.1 q.2 := by linarith only [hrLe]
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
    have hgtInt : IntegrableOn g_t K := (hPDE.gt_memLp K hKComp hKSubΩ).integrable one_le_two
    have hgyLp : MemLp g_y 2 (volume.restrict K) := hPDE.gy_memLp K hKComp hKSubΩ
    have haLp : MemLp a 2 (volume.restrict K) :=
      MemLp.of_bound (haMeas.mono_measure (Measure.restrict_mono hKSubΩ le_rfl)) Lam
        (ae_restrict_of_ae_restrict_of_subset hKSubΩ haBd)
    have hagyInt : IntegrableOn (fun p => a p * g_y p) K := haLp.integrable_mul hgyLp
    let φ_n (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
      { rIn := r₀ / (2 * ((n + 2 : ℕ) : ℝ))
        rOut := r₀ / ((n + 2 : ℕ) : ℝ)
        rIn_pos := by positivity
        rIn_lt_rOut := by
          have hP : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          rw [div_lt_div_iff₀ (by positivity) hP]; nlinarith only [hr₀Pos, hP] }
    let ρ (n : ℕ) : ℝ × ℝ → ℝ := (φ_n n).normed volume
    let ψ_n (n : ℕ) : ℝ × ℝ → ℝ := ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
    have hψnSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ_n n) :=
      (φ_n n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ_n n).contDiff_normed hψ.continuous.locallyIntegrable
    have hψnSuppSub (n : ℕ) : tsupport (ψ_n n) ⊆ K := by
      refine closure_minimal (fun x hx => ?_) hKComp.isClosed
      by_contra hNotK
      apply hx
      dsimp only [ψ_n, MeasureTheory.convolution]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      simp only [Pi.zero_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      by_cases ht : t ∈ tsupport (ρ n)
      · rw [(φ_n n).tsupport_normed_eq (μ := volume)] at ht
        have hNorm : ‖t‖ ≤ r₀ := by
          have h1 : ‖t‖ ≤ r₀ / ((n + 2 : ℕ) : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using ht
          exact h1.trans (div_le_self hr₀Pos.le (by exact_mod_cast (by omega : 1 ≤ n + 2)))
        have hNotψ : x - t ∉ tsupport ψ := fun hψMem =>
          hNotK (hPadK (x - t) hψMem (by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel]; exact hNorm))
        rw [image_eq_zero_of_notMem_tsupport hNotψ, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
    have hψnHasComp (n : ℕ) : HasCompactSupport (ψ_n n) :=
      hKComp.of_isClosed_subset (isClosed_tsupport _) (hψnSuppSub n)
    have hDerivEq (n : ℕ) (p v : ℝ × ℝ) :
        fderiv ℝ (ψ_n n) p v = (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun q => fderiv ℝ ψ q v)) p := by
      have hd := hSupp.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        ((φ_n n).continuous_normed (μ := volume)).locallyIntegrable hψ p
      rw [hd.fderiv]
      dsimp only [MeasureTheory.convolution]
      have hInt : Integrable (fun t : ℝ × ℝ => ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (ℝ × ℝ)) (ρ n t) (fderiv ℝ ψ (p - t))) volume := by
        have hEqSmul : (fun t : ℝ × ℝ => ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (ℝ × ℝ)) (ρ n t) (fderiv ℝ ψ (p - t))) =
            fun t => ρ n t • fderiv ℝ ψ (p - t) := funext fun t => ContinuousLinearMap.ext fun w => by simp
        rw [hEqSmul]
        refine (((φ_n n).continuous_normed (μ := volume)).smul
          ((hψ.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
        exact HasCompactSupport.of_support_subset_isCompact
          ((φ_n n).hasCompactSupport_normed (μ := volume)).isCompact fun t ht =>
            subset_tsupport (ρ n) fun h0 => Function.mem_support.mp ht (by
              change (ρ n t) • fderiv ℝ ψ (p-t) = 0
              rw [h0,zero_smul])
      have hEval := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hInt
      change (ContinuousLinearMap.apply ℝ ℝ v) _ = _
      rw [← hEval]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hDerivUnif (v : ℝ × ℝ) : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ × ℝ,
        |fderiv ℝ (ψ_n n) p v - fderiv ℝ ψ p v| ≤ ε := by
      intro ε hε
      let g (q : ℝ × ℝ) : ℝ := fderiv ℝ ψ q v
      have hgCont : Continuous g := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hgSupp : HasCompactSupport g :=
        HasCompactSupport.of_support_subset_isCompact hSupp fun q hq => by
          by_contra hNot
          have h0 : fderiv ℝ ψ q = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
          exact hq (by dsimp only [g]; simp [h0])
      obtain ⟨δ, hδPos, hδ⟩ := Metric.uniformContinuous_iff.mp (hgSupp.uniformContinuous_of_continuous hgCont) ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r₀ / δ)
      refine ⟨N₀, fun n hn p => ?_⟩
      rw [hDerivEq n p v]
      have hRad : (φ_n n).rOut < δ := by
        dsimp only [φ_n]
        rw [div_lt_iff₀ (by positivity)]
        have h1 : r₀ < (N₀ : ℝ) * δ := (div_lt_iff₀ hδPos).mp hN₀
        have h2 : (N₀ : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < n + 2)
        nlinarith only [h1, h2, hδPos]
      have hDist := (φ_n n).dist_normed_convolution_le (μ := volume) (g := g) (x₀ := p) (ε := ε)
        hgCont.aestronglyMeasurable (fun y hy => (hδ ((Metric.mem_ball.mp hy).trans hRad)).le)
      simpa only [Real.dist_eq] using hDist
    have hMulContInt {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h K) {φ : ℝ × ℝ → ℝ} (hφC : Continuous φ) :
        IntegrableOn (fun p => h p * φ p) K := by
      obtain ⟨M, hM⟩ := (hKComp.image_of_continuousOn hφC.continuousOn.norm).bddAbove
      refine (hh.norm.const_mul (max M 0)).mono'
        (hh.aestronglyMeasurable.mul (hφC.continuousOn.aestronglyMeasurable hKComp.measurableSet)) ?_
      filter_upwards [ae_restrict_mem hKComp.measurableSet] with p hp
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)
    have hIntConv {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h K) (v : ℝ × ℝ) :
        Tendsto (fun n => ∫ p : ℝ × ℝ, h p * fderiv ℝ (ψ_n n) p v) atTop (𝓝 (∫ p : ℝ × ℝ, h p * fderiv ℝ ψ p v)) := by
      have hOutN (n : ℕ) : (∫ p : ℝ × ℝ, h p * fderiv ℝ (ψ_n n) p v) = ∫ p in K, h p * fderiv ℝ (ψ_n n) p v :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have h0 : fderiv ℝ (ψ_n n) p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (hψnSuppSub n (tsupport_fderiv_subset ℝ h'))
          simp [h0]).symm
      have hOut0 : (∫ p : ℝ × ℝ, h p * fderiv ℝ ψ p v) = ∫ p in K, h p * fderiv ℝ ψ p v :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
            hp (hPadK p (tsupport_fderiv_subset ℝ h') (Metric.mem_closedBall_self hr₀Pos.le))
          simp [h0]).symm
      simp_rw [hOutN]; rw [hOut0]
      let H_norm : ℝ := ∫ p in K, ‖h p‖
      have hHNN : 0 ≤ H_norm := setIntegral_nonneg hKComp.measurableSet fun _ _ => norm_nonneg _
      have hIntLim : IntegrableOn (fun p => h p * fderiv ℝ ψ p v) K :=
        hMulContInt hh ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hIntN (n : ℕ) : IntegrableOn (fun p => h p * fderiv ℝ (ψ_n n) p v) K :=
        hMulContInt hh (((hψnSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hDerivUnif v (ε / (2 * (H_norm + 1))) (by positivity)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq, ← integral_sub (hIntN n) hIntLim, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
      have h2 : (∫ p in K, ‖h p * fderiv ℝ (ψ_n n) p v - h p * fderiv ℝ ψ p v‖) ≤ (ε / (2 * (H_norm + 1))) * H_norm := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ((hIntN n).sub hIntLim).norm (hh.norm.const_mul _) hKComp.measurableSet fun p _ => ?_
        rw [← mul_sub, norm_mul, Real.norm_eq_abs (fderiv ℝ (ψ_n n) p v - fderiv ℝ ψ p v), mul_comm]
        exact mul_le_mul_of_nonneg_right (hN₀ n hn p) (norm_nonneg _)
      have hLt : (ε / (2 * (H_norm + 1))) * H_norm < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith only [hε, hHNN]
      exact h2.trans_lt hLt
    have hIntOfK {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h K) {φ : ℝ × ℝ → ℝ}
        (hφC : Continuous φ) (hφS : tsupport φ ⊆ K) : Integrable (fun p : ℝ × ℝ => h p * φ p) volume := by
      refine ((integrable_indicator_iff hKComp.measurableSet).mpr (hMulContInt hh hφC)).congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ K
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; dsimp only
        rw [image_eq_zero_of_notMem_tsupport fun h' => hp (hφS h'), mul_zero]
    have hSuppApply {f : ℝ × ℝ → ℝ} (v : ℝ × ℝ) : tsupport (fun p => fderiv ℝ f p v) ⊆ tsupport f :=
      (closure_minimal (fun p hp => subset_tsupport _ (fun h0 => (Function.mem_support.mp hp) (by rw [h0]; simp))) (isClosed_tsupport _)).trans (tsupport_fderiv_subset ℝ)
    have hLimL := (hIntConv hgtInt (1, 0)).add (hIntConv hagyInt (0, 1))
    have hEqAll (n : ℕ) :
        (∫ p : ℝ × ℝ, g_t p * fderiv ℝ (ψ_n n) p (1, 0)) + (∫ p : ℝ × ℝ, (a p * g_y p) * fderiv ℝ (ψ_n n) p (0, 1)) = 0 := by
      have hC1 : Continuous (fun p => fderiv ℝ (ψ_n n) p (1, 0)) := ((hψnSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const
      have hC2 : Continuous (fun p => fderiv ℝ (ψ_n n) p (0, 1)) := ((hψnSmooth n).continuous_fderiv (by simp)).clm_apply continuous_const
      have hS1 : tsupport (fun p => fderiv ℝ (ψ_n n) p (1, 0)) ⊆ K :=
        (hSuppApply (1, 0)).trans (hψnSuppSub n)
      have hS2 : tsupport (fun p => fderiv ℝ (ψ_n n) p (0, 1)) ⊆ K :=
        (hSuppApply (0, 1)).trans (hψnSuppSub n)
      rw [← integral_add (hIntOfK hgtInt hC1 hS1) (hIntOfK hagyInt hC2 hS2)]
      have h0 := hPDE.weak_pde (ψ_n n) (hψnSmooth n) (hψnHasComp n) ((hψnSuppSub n).trans hKSubΩ)
      simpa using h0
    have hC1 : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hC2 : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hS0 : tsupport ψ ⊆ K := fun p hp => hPadK p hp (Metric.mem_closedBall_self hr₀Pos.le)
    have hS1 : tsupport (fun p => fderiv ℝ ψ p (1, 0)) ⊆ K := (hSuppApply (1, 0)).trans hS0
    have hS2 : tsupport (fun p => fderiv ℝ ψ p (0, 1)) ⊆ K := (hSuppApply (0, 1)).trans hS0
    rw [integral_add (hIntOfK hgtInt hC1 hS1) (hIntOfK hagyInt hC2 hS2)]
    exact tendsto_nhds_unique hLimL (tendsto_const_nhds.congr fun n => (hEqAll n).symm)
  · rw [Set.not_nonempty_iff_eq_empty] at hNe
    have hZero (p : ℝ × ℝ) : fderiv ℝ ψ p = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => by have := tsupport_fderiv_subset ℝ h; rw [hNe] at this; exact this
    simp [hZero]

set_option maxHeartbeats 600000 in
/-- **Weak 2D Caccioppoli Inequality** (requiring ONLY `ContinuousOn w Ω` and measurable `lam ≤ a ≤ Lam` a.e.,
no `ContDiffOn ℝ 1 w` and no `ContinuousOn a`!):
for `closedBall p₀ R ⊆ Ω`, `0 < r < R`, and any `c : ℝ`:
`∫_{ball p₀ r} (g_t² + g_y²) ≤ (80 * max 1 Lam / min 1 lam) / (R - r)² * ∫_{ball p₀ R \ ball p₀ r} (w - c)²`. -/
theorem weak_caccioppoli_ball {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {r R lam Lam : ℝ} (hr : 0 < r) (hrR : r < R) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hClosSub : Metric.closedBall p₀ R ⊆ Ω)
    {a w g_t g_y : ℝ × ℝ → ℝ}
    (haMeas : AEStronglyMeasurable a (volume.restrict Ω))
    (haBnd : ∀ᵐ p ∂volume.restrict Ω, lam ≤ a p ∧ a p ≤ Lam)
    (hwCont : ContinuousOn w Ω)
    (hPDE : IsWeakDivEllipticRHS Ω a (fun _ => 0) (fun _ => 0) w g_t g_y) (c : ℝ) :
    (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤
      (80 * max 1 Lam / min 1 lam) / (R - r) ^ 2 *
        (∫ p in Metric.ball p₀ R \ Metric.ball p₀ r, (w p - c) ^ 2) := by
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hLamPos : 0 < Lam := hlam.trans_le hLam
  let R' : ℝ := (r + 3 * R) / 4
  have hrR' : r < R' := by dsimp only [R']; linarith only [hrR]
  have hR'R : R' < R := by dsimp only [R']; linarith only [hrR]
  let η : ℝ × ℝ → ℝ := cubicCutoff2D p₀ r R'
  have hηCD1 : ContDiff ℝ 1 η := cubicCutoff2D_contDiff p₀ hr hrR'
  have hηSupp : tsupport η ⊆ Metric.closedBall p₀ R' := cubicCutoff2D_tsupport_subset p₀ hrR'
  have hBallSubΩ : Metric.ball p₀ R ⊆ Ω := Metric.ball_subset_closedBall.trans hClosSub
  let B := Metric.ball p₀ R
  have hwLpB : MemLp w 2 (volume.restrict B) :=
    (hPDE.w_memLp (Metric.closedBall p₀ R) (isCompact_closedBall p₀ R) hClosSub).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have hgtLpB : MemLp g_t 2 (volume.restrict B) :=
    (hPDE.gt_memLp (Metric.closedBall p₀ R) (isCompact_closedBall p₀ R) hClosSub).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have hgyLpB : MemLp g_y 2 (volume.restrict B) :=
    (hPDE.gy_memLp (Metric.closedBall p₀ R) (isCompact_closedBall p₀ R) hClosSub).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have haAbsBnd : ∀ᵐ p ∂volume.restrict Ω, |a p| ≤ Lam := haBnd.mono fun _ hp =>
    abs_le.mpr ⟨by linarith only [hp.1, hlam, hLamPos], hp.2⟩
  have haLpB : MemLp a 2 (volume.restrict B) := by
    haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    exact MemLp.of_bound (haMeas.mono_measure (Measure.restrict_mono hBallSubΩ le_rfl)) Lam
      (ae_restrict_of_ae_restrict_of_subset hBallSubΩ haAbsBnd)
  -- Mollify `w₀, gt₀, gy₀` on `B` with radius `(R - R') / (4 * (k + 2)) < (R - R') / 2`:
  let w₀ := B.indicator w
  let gt₀ := B.indicator g_t
  let gy₀ := B.indicator g_y
  have hgt₀Lp : MemLp gt₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgtLpB
  have hgy₀Lp : MemLp gy₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgyLpB
  let δ_m : ℝ := (R - R') / 2
  have hδmPos : 0 < δ_m := by dsimp only [δ_m]; linarith only [hR'R]
  have hδmLt : δ_m < R := by dsimp only [δ_m, R']; linarith only [hr, hrR]
  have hR'Sub : Metric.closedBall p₀ R' ⊆ Metric.ball p₀ (R - δ_m) :=
    Metric.closedBall_subset_ball (by dsimp only [δ_m]; linarith only [hR'R])
  let φ_k (k : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
    ⟨δ_m / (4 * ((k + 2 : ℕ) : ℝ)), δ_m / (2 * ((k + 2 : ℕ) : ℝ)), by positivity,
      by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδmPos, (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]⟩
  have hφkRad (k : ℕ) : (φ_k k).rOut < δ_m := by
    change δ_m / (2 * ((k + 2 : ℕ) : ℝ)) < δ_m
    have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    exact div_lt_self hδmPos (by linarith only [h2])
  have hφkTend0 : Tendsto (fun k => (φ_k k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => δ_m / (2 * ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0)
    have hEq : (fun k : ℕ => δ_m / (2 * ((k + 2 : ℕ) : ℝ))) = fun k : ℕ => (δ_m / 2) / ((k + 2 : ℕ) : ℝ) :=
      funext fun k => by ring
    rw [hEq]; exact (tendsto_const_div_atTop_nhds_zero_nat (δ_m / 2)).comp (tendsto_add_atTop_nat 2)
  -- For each `k`, test `weak_pde_of_contDiff1_bdd` against `ψ_k p := (η p)² * (prodMollify (φ_k k) w₀ p - c)`:
  have hTestK (k : ℕ) :
      (∫ p in B, ((η p) ^ 2 * (g_t p * prodMollify (φ_k k) gt₀ p + a p * g_y p * prodMollify (φ_k k) gy₀ p) +
        2 * η p * (prodMollify (φ_k k) w₀ p - c) *
          (g_t p * fderiv ℝ η p (1, 0) + a p * g_y p * fderiv ℝ η p (0, 1)))) = 0 := by
    obtain ⟨hwkCD, hwkFD⟩ := weak_mollify_fderiv hδmPos hδmLt hClosSub hwLpB hgtLpB hgyLpB
      hPDE.weak_dt hPDE.weak_dy (φ_k k) (hφkRad k)
    let ψ_k : ℝ × ℝ → ℝ := fun p => (η p) ^ 2 * (prodMollify (φ_k k) w₀ p - c)
    have hψkCD1 : ContDiff ℝ 1 ψ_k := (hηCD1.pow 2).mul ((hwkCD.of_le (WithTop.coe_le_coe.mpr le_top)).sub contDiff_const)
    have hψkSupp : tsupport ψ_k ⊆ Metric.closedBall p₀ R' := by
      refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
      by_contra hNot
      have h0 : η p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (hηSupp h)
      exact hp (by dsimp only [ψ_k]; simp [h0])
    have hψkComp : HasCompactSupport ψ_k := (isCompact_closedBall p₀ R').of_isClosed_subset (isClosed_tsupport _) hψkSupp
    have hψkSubΩ : tsupport ψ_k ⊆ Ω := hψkSupp.trans (Metric.closedBall_subset_closedBall hR'R.le |>.trans hClosSub)
    have h0 := weak_pde_of_contDiff1_bdd hΩ hLamPos.le haMeas haAbsBnd hPDE hψkCD1 hψkComp hψkSubΩ
    have hOut0 (p : ℝ × ℝ) (hp : p ∉ B) : fderiv ℝ ψ_k p = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hp (Metric.closedBall_subset_ball hR'R (hψkSupp (tsupport_fderiv_subset ℝ h)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun p hp => by simp [hOut0 p hp]] at h0
    refine (setIntegral_congr_fun measurableSet_ball fun p hp => ?_).trans h0
    by_cases hpIn : p ∈ Metric.ball p₀ (R - δ_m)
    · have hdη : HasFDerivAt η (fderiv ℝ η p) p := (hηCD1.differentiable one_ne_zero p).hasFDerivAt
      have hdη2 : HasFDerivAt (fun q => (η q) ^ 2) ((2 * η p) • fderiv ℝ η p) p := by
        have h := hdη.mul hdη
        have hFun : (fun q => (η q) ^ 2) = η * η := funext fun q => sq (η q)
        rw [hFun]; convert h using 1; apply ContinuousLinearMap.ext; intro x; simp; ring
      have hdProd := hdη2.mul ((hwkFD p hpIn).sub_const c)
      have hFD : fderiv ℝ ψ_k p = (prodMollify (φ_k k) w₀ p - c) • ((2 * η p) • fderiv ℝ η p) +
          (η p) ^ 2 • (prodMollify (φ_k k) gt₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            prodMollify (φ_k k) gy₀ p • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        rw [add_comm]; exact hdProd.fderiv
      rw [hFD]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add]
      ring
    · have hNotR' : p ∉ Metric.closedBall p₀ R' := fun h => hpIn (hR'Sub h)
      have hη0 : η p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNotR' (hηSupp h)
      have hdψ0 : fderiv ℝ ψ_k p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNotR' (hψkSupp (tsupport_fderiv_subset ℝ h))
      simp [hη0, hdψ0]
  -- Pass `k → ∞` in `hTestK k` to get `∫_B (η² (g_t² + a g_y²) + 2 η (w - c) (g_t η_t + a g_y η_y)) = 0`!
  -- Bound `|η| ≤ 1`, `|η_t|, |η_y| ≤ 2 / (R - r)`, and `|a| ≤ Lam` a.e. on `B`:
  have hIntAgy : MemLp (fun p => a p * g_y p) 2 (volume.restrict B) := by
    refine MemLp.mono (hgyLpB.const_mul Lam) (haLpB.aestronglyMeasurable.mul hgyLpB.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBallSubΩ haAbsBnd] with p hp
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hLamPos]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  have hMulη2Lp {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict B)) :
      MemLp (fun p => (η p) ^ 2 * f p) 2 (volume.restrict B) := by
    refine MemLp.mono hf ((((hηCD1.continuous.pow 2).aestronglyMeasurable).mono_measure Measure.restrict_le_self).mul hf.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun p => ?_
    have hηB := cubicCutoff2D_bounds p₀ hr hrR' p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith only [hηB.1, hηB.2])
  have hBndInner (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 (volume.restrict B))
      (g : ℝ × ℝ → ℝ) (hg : MemLp g 2 (volume.restrict B)) :
      Tendsto (fun k => ∫ p in B, f p * prodMollify (φ_k k) (B.indicator g) p)
        atTop (𝓝 (∫ p in B, f p * g p)) := by
    have hg₀Lp : MemLp (B.indicator g) 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hg
    have hLim0 := prodMollify_L2_tendsto hφkTend0 hg₀Lp
    have hfNormNN : 0 ≤ ∫ p in B, (f p) ^ 2 := setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hDenPos : 0 < Real.sqrt (∫ p in B, (f p) ^ 2) + 1 := by linarith only [Real.sqrt_nonneg (∫ p in B, (f p) ^ 2)]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hLim0) ((ε / (2 * (Real.sqrt (∫ p in B, (f p) ^ 2) + 1))) ^ 2) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have hMkLp : MemLp (prodMollify (φ_k k) (B.indicator g)) 2 (volume.restrict B) :=
      (prodMollify_L2_contraction (φ_k k) hg₀Lp).1.restrict B
    have hI1 : IntegrableOn (fun p => f p * prodMollify (φ_k k) (B.indicator g) p) B := hf.integrable_mul hMkLp
    have hI2 : IntegrableOn (fun p => f p * g p) B := hf.integrable_mul hg
    rw [Real.dist_eq, ← integral_sub hI1 hI2]
    have hSubEq : (fun p => f p * prodMollify (φ_k k) (B.indicator g) p - f p * g p) =
        fun p => f p * (prodMollify (φ_k k) (B.indicator g) p - g p) := funext fun p => by ring
    rw [hSubEq]
    -- Cauchy–Schwarz `|∫_B f * d| ≤ √(∫_B f²) * √(∫_B d²)`:
    have hdLp : MemLp (fun p => prodMollify (φ_k k) (B.indicator g) p - g p) 2 (volume.restrict B) := hMkLp.sub hg
    have hCS : |∫ p in B, f p * (prodMollify (φ_k k) (B.indicator g) p - g p)| ≤
        Real.sqrt (∫ p in B, (f p) ^ 2) * Real.sqrt (∫ p in B, (prodMollify (φ_k k) (B.indicator g) p - g p) ^ 2) := by
      have hInner : (∫ p in B, f p * (prodMollify (φ_k k) (B.indicator g) p - g p)) =
          @inner ℝ _ _ (hf.toLp f) (hdLp.toLp _) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp, hdLp.coeFn_toLp] with p hp1 hp2
        rw [RCLike.inner_apply, conj_trivial, hp1, hp2, mul_comm]
      have hN1 : ‖hf.toLp f‖ = Real.sqrt (∫ p in B, (f p) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with p hp; rw [RCLike.inner_apply, conj_trivial, hp, sq]
      have hN2 : ‖hdLp.toLp (fun p => prodMollify (φ_k k) (B.indicator g) p - g p)‖ =
          Real.sqrt (∫ p in B, (prodMollify (φ_k k) (B.indicator g) p - g p) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hdLp.coeFn_toLp] with p hp; rw [RCLike.inner_apply, conj_trivial, hp, sq]
      rw [hInner, ← hN1, ← hN2, ← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    have hDiffLe : (∫ p in B, (prodMollify (φ_k k) (B.indicator g) p - g p) ^ 2) ≤
        ∫ p : ℝ × ℝ, (prodMollify (φ_k k) (B.indicator g) p - B.indicator g p) ^ 2 := by
      have hEq : (∫ p in B, (prodMollify (φ_k k) (B.indicator g) p - g p) ^ 2) =
          ∫ p in B, (prodMollify (φ_k k) (B.indicator g) p - B.indicator g p) ^ 2 :=
        setIntegral_congr_fun measurableSet_ball fun p hp => by rw [Set.indicator_of_mem hp]
      rw [hEq]
      exact setIntegral_le_integral (((prodMollify_L2_contraction (φ_k k) hg₀Lp).1.sub hg₀Lp).integrable_sq)
        (Eventually.of_forall fun _ => sq_nonneg _)
    have hSmall : (∫ p : ℝ × ℝ, (prodMollify (φ_k k) (B.indicator g) p - B.indicator g p) ^ 2) <
        (ε / (2 * (Real.sqrt (∫ p in B, (f p) ^ 2) + 1))) ^ 2 := by
      have h1 := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    have hSqrtLe : Real.sqrt (∫ p in B, (prodMollify (φ_k k) (B.indicator g) p - g p) ^ 2) ≤
        ε / (2 * (Real.sqrt (∫ p in B, (f p) ^ 2) + 1)) := by
      have h1 := Real.sqrt_le_sqrt (hDiffLe.trans hSmall.le)
      rwa [Real.sqrt_sq (by positivity)] at h1
    refine (hCS.trans (mul_le_mul_of_nonneg_left hSqrtLe (Real.sqrt_nonneg _))).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith only [hε, Real.sqrt_nonneg (∫ p in B, (f p) ^ 2)]
  -- Also `w_k → w` uniformly on `closedBall p₀ R'`:
  have hwUnif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ q ∈ Metric.closedBall p₀ R',
      |prodMollify (φ_k k) w₀ q - w q| ≤ ε := by
    intro ε hε
    have hUC := (isCompact_closedBall p₀ R).uniformContinuousOn_of_continuous (hwCont.mono hClosSub)
    obtain ⟨δ, hδPos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφkTend0) (min δ δ_m) (lt_min hδPos hδmPos)
    refine ⟨N, fun k hk q hq => ?_⟩
    have hOutLt : (φ_k k).rOut < min δ δ_m := by
      have h1 := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (φ_k k).rOut_pos] at h1
    have hqB : q ∈ B := Metric.closedBall_subset_ball hR'R hq
    have hDist := (φ_k k).dist_normed_convolution_le (μ := volume) (g := w₀) (x₀ := q) (ε := ε)
      ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hwLpB).aestronglyMeasurable fun y hy => by
        have hyB : y ∈ B := by
          rw [Metric.mem_ball] at hy ⊢; rw [Metric.mem_closedBall] at hq
          calc dist y p₀ ≤ dist y q + dist q p₀ := dist_triangle _ _ _
            _ < (φ_k k).rOut + R' := add_lt_add_of_lt_of_le hy hq
            _ < R := by have hLt := hOutLt.trans_le (min_le_right _ _); dsimp only [δ_m] at hLt; linarith only [hLt, hR'R]
        dsimp only [w₀]; rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hqB]
        exact (hδ y (Metric.ball_subset_closedBall hyB) q (Metric.ball_subset_closedBall hqB)
          ((Metric.mem_ball.mp hy).trans (hOutLt.trans_le (min_le_left _ _)))).le
    dsimp only [prodMollify, w₀] at hDist ⊢
    rwa [Set.indicator_of_mem hqB, Real.dist_eq] at hDist
  -- Deduce limit of the `w_k - c` term:
  let H_grad (p : ℝ × ℝ) : ℝ := 2 * η p * (g_t p * fderiv ℝ η p (1, 0) + a p * g_y p * fderiv ℝ η p (0, 1))
  have hHgradInt : IntegrableOn H_grad B := by
    haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    have hηC : Continuous (fun p => 2 * η p * fderiv ℝ η p (1, 0)) :=
      (continuous_const.mul hηCD1.continuous).mul ((hηCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hηC2 : Continuous (fun p => 2 * η p * fderiv ℝ η p (0, 1)) :=
      (continuous_const.mul hηCD1.continuous).mul ((hηCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hM1 : MemLp (fun p => 2 * η p * fderiv ℝ η p (1, 0)) 2 (volume.restrict B) := by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ R).image hηC.norm).bddAbove
      refine MemLp.of_bound (hηC.aestronglyMeasurable.mono_measure Measure.restrict_le_self) (max M 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
      exact (hM ⟨p, Metric.ball_subset_closedBall hp, rfl⟩).trans (le_max_left M 0)
    have hM2 : MemLp (fun p => 2 * η p * fderiv ℝ η p (0, 1)) 2 (volume.restrict B) := by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ R).image hηC2.norm).bddAbove
      refine MemLp.of_bound (hηC2.aestronglyMeasurable.mono_measure Measure.restrict_le_self) (max M 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
      exact (hM ⟨p, Metric.ball_subset_closedBall hp, rfl⟩).trans (le_max_left M 0)
    have hEq : H_grad = fun p => (2 * η p * fderiv ℝ η p (1, 0)) * g_t p +
        (2 * η p * fderiv ℝ η p (0, 1)) * (a p * g_y p) := funext fun p => by dsimp only [H_grad]; ring
    rw [hEq]; exact (hM1.integrable_mul hgtLpB).add (hM2.integrable_mul hIntAgy)
  have hLimW : Tendsto (fun k => ∫ p in B, (prodMollify (φ_k k) w₀ p - c) * H_grad p)
      atTop (𝓝 (∫ p in B, (w p - c) * H_grad p)) := by
    let HN : ℝ := ∫ p in B, ‖H_grad p‖
    have hHNNN : 0 ≤ HN := setIntegral_nonneg measurableSet_ball fun _ _ => norm_nonneg _
    have hMulC {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Metric.closedBall p₀ R)) :
        IntegrableOn (fun p => f p * H_grad p) B := by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ R).image_of_continuousOn hf.norm).bddAbove
      refine (hHgradInt.norm.const_mul (max M 0)).mono'
        (((hf.aestronglyMeasurable measurableSet_closedBall).mono_measure
          (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)).mul hHgradInt.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, Metric.ball_subset_closedBall hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)
    have hILim : IntegrableOn (fun p => (w p - c) * H_grad p) B := hMulC ((hwCont.mono hClosSub).sub continuousOn_const)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hwUnif (ε / (2 * (HN + 1))) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have hCk : Continuous (fun p => prodMollify (φ_k k) w₀ p - c) :=
      ((φ_k k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ_k k).continuous_normed (((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hwLpB).locallyIntegrable one_le_two)).sub continuous_const
    have hIK : IntegrableOn (fun p => (prodMollify (φ_k k) w₀ p - c) * H_grad p) B := hMulC hCk.continuousOn
    rw [Real.dist_eq, ← integral_sub hIK hILim, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
    have hLe : (∫ p in B, ‖(prodMollify (φ_k k) w₀ p - c) * H_grad p - (w p - c) * H_grad p‖) ≤
        (ε / (2 * (HN + 1))) * HN := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hIK.sub hILim).norm (hHgradInt.norm.const_mul _) measurableSet_ball fun p _ => ?_
      rw [← sub_mul, show (prodMollify (φ_k k) w₀ p - c) - (w p - c) = prodMollify (φ_k k) w₀ p - w p by ring,
        norm_mul, Real.norm_eq_abs (prodMollify (φ_k k) w₀ p - w p)]
      by_cases hpR' : p ∈ Metric.closedBall p₀ R'
      · exact mul_le_mul_of_nonneg_right (hN k hk p hpR') (norm_nonneg _)
      · have hη0 : η p = 0 := image_eq_zero_of_notMem_tsupport fun h => hpR' (hηSupp h)
        have hH0 : H_grad p = 0 := by dsimp only [H_grad]; simp [hη0]
        simp [hH0]
    have hLt : (ε / (2 * (HN + 1))) * HN < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith only [hε, hHNNN]
    exact hLe.trans_lt hLt
  -- Combine all three limits to get `∫_B (η² (g_t² + a g_y²) + (w - c) H_grad) = 0`!
  have hLim1 := hBndInner (fun p => (η p) ^ 2 * g_t p) (hMulη2Lp hgtLpB) g_t hgtLpB
  have hLim2 := hBndInner (fun p => (η p) ^ 2 * (a p * g_y p)) (hMulη2Lp hIntAgy) g_y hgyLpB
  have hSumLim := (hLim1.add hLim2).add hLimW
  have hEqSum (k : ℕ) :
      ((∫ p in B, (η p) ^ 2 * g_t p * prodMollify (φ_k k) gt₀ p) +
        (∫ p in B, (η p) ^ 2 * (a p * g_y p) * prodMollify (φ_k k) gy₀ p)) +
        (∫ p in B, (prodMollify (φ_k k) w₀ p - c) * H_grad p) = 0 := by
    have hI1 : IntegrableOn (fun p => (η p) ^ 2 * g_t p * prodMollify (φ_k k) gt₀ p) B :=
      (hMulη2Lp hgtLpB).integrable_mul ((prodMollify_L2_contraction (φ_k k) hgt₀Lp).1.restrict B)
    have hI2 : IntegrableOn (fun p => (η p) ^ 2 * (a p * g_y p) * prodMollify (φ_k k) gy₀ p) B :=
      (hMulη2Lp hIntAgy).integrable_mul ((prodMollify_L2_contraction (φ_k k) hgy₀Lp).1.restrict B)
    have hCk : Continuous (fun p => prodMollify (φ_k k) w₀ p - c) :=
      ((φ_k k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ_k k).continuous_normed (((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hwLpB).locallyIntegrable one_le_two)).sub continuous_const
    have hI3 : IntegrableOn (fun p => (prodMollify (φ_k k) w₀ p - c) * H_grad p) B := by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ R).image hCk.norm).bddAbove
      refine (hHgradInt.norm.const_mul (max M 0)).mono'
        ((hCk.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul hHgradInt.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, Metric.ball_subset_closedBall hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)
    have hI12 : IntegrableOn (fun p => (η p) ^ 2 * g_t p * prodMollify (φ_k k) gt₀ p +
        (η p) ^ 2 * (a p * g_y p) * prodMollify (φ_k k) gy₀ p) B := hI1.add hI2
    rw [← integral_add hI1 hI2, ← integral_add hI12 hI3, ← hTestK k]
    exact setIntegral_congr_fun measurableSet_ball fun p _ => by dsimp only [H_grad]; ring
  have hExact0 :
      ((∫ p in B, (η p) ^ 2 * g_t p * g_t p) + (∫ p in B, (η p) ^ 2 * (a p * g_y p) * g_y p)) +
        (∫ p in B, (w p - c) * H_grad p) = 0 :=
    tendsto_nhds_unique hSumLim (tendsto_const_nhds.congr fun k => (hEqSum k).symm)
  -- Pointwise Young inequality a.e. on `B`:
  let LHS_fn (p : ℝ × ℝ) : ℝ := (η p) ^ 2 * ((g_t p) ^ 2 + a p * (g_y p) ^ 2)
  let RHS_w (p : ℝ × ℝ) : ℝ := (w p - c) ^ 2 * (5 * (fderiv ℝ η p (1, 0)) ^ 2 + (4 * a p + 1) * (fderiv ℝ η p (0, 1)) ^ 2)
  have hIntL1 : IntegrableOn (fun p => (η p) ^ 2 * g_t p * g_t p) B := (hMulη2Lp hgtLpB).integrable_mul hgtLpB
  have hIntL2 : IntegrableOn (fun p => (η p) ^ 2 * (a p * g_y p) * g_y p) B := (hMulη2Lp hIntAgy).integrable_mul hgyLpB
  have hIntLHS : IntegrableOn LHS_fn B := (hIntL1.add hIntL2).congr (ae_of_all _ fun p => by dsimp only [Pi.add_apply, LHS_fn]; ring)
  have hIntW : IntegrableOn (fun p => (w p - c) * H_grad p) B := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ R).image_of_continuousOn ((hwCont.mono hClosSub).sub continuousOn_const).norm).bddAbove
    refine (hHgradInt.norm.const_mul (max M 0)).mono'
      (((((hwCont.mono hClosSub).sub continuousOn_const).aestronglyMeasurable measurableSet_closedBall).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)).mul hHgradInt.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, Metric.ball_subset_closedBall hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)
  have hIntRHS : IntegrableOn RHS_w B := by
    haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    have hηtC : Continuous (fun p => (fderiv ℝ η p (1, 0)) ^ 2) := ((hηCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    have hηyC : Continuous (fun p => (fderiv ℝ η p (0, 1)) ^ 2) := ((hηCD1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    have hwC : ContinuousOn (fun p => (w p - c) ^ 2) (Metric.closedBall p₀ R) := ((hwCont.mono hClosSub).sub continuousOn_const).pow 2
    obtain ⟨Mw, hMw⟩ := ((isCompact_closedBall p₀ R).image_of_continuousOn hwC.norm).bddAbove
    obtain ⟨M1, hM1⟩ := ((isCompact_closedBall p₀ R).image hηtC.norm).bddAbove
    obtain ⟨M2, hM2⟩ := ((isCompact_closedBall p₀ R).image hηyC.norm).bddAbove
    have hMeasR : AEStronglyMeasurable RHS_w (volume.restrict B) :=
      ((hwC.aestronglyMeasurable measurableSet_closedBall).mono_measure (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)).mul
        (((hηtC.aestronglyMeasurable.mono_measure Measure.restrict_le_self).const_mul 5).add
          ((((haLpB.aestronglyMeasurable.const_mul 4).add aestronglyMeasurable_const)).mul
            (hηyC.aestronglyMeasurable.mono_measure Measure.restrict_le_self)))
    have hConstInt : IntegrableOn (fun _ : ℝ × ℝ => max Mw 0 * (5 * max M1 0 + (4 * Lam + 1) * max M2 0)) B :=
      integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne)
    refine hConstInt.mono' hMeasR ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae_restrict_of_subset hBallSubΩ haBnd] with p hp hap
    have h1 : (w p - c) ^ 2 ≤ max Mw 0 := by
      have := hMw ⟨p, Metric.ball_subset_closedBall hp, rfl⟩; dsimp only at this; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
      exact this.trans (le_max_left Mw 0)
    have h2 : (fderiv ℝ η p (1, 0)) ^ 2 ≤ max M1 0 := by
      have := hM1 ⟨p, Metric.ball_subset_closedBall hp, rfl⟩; dsimp only at this; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
      exact this.trans (le_max_left M1 0)
    have h3 : (fderiv ℝ η p (0, 1)) ^ 2 ≤ max M2 0 := by
      have := hM2 ⟨p, Metric.ball_subset_closedBall hp, rfl⟩; dsimp only at this; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
      exact this.trans (le_max_left M2 0)
    have hApPos : 0 ≤ a p := (hlam.trans_le hap.1).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [RHS_w]; positivity)]
    change (w p - c) ^ 2 * (5 * (fderiv ℝ η p (1, 0)) ^ 2 + (4 * a p + 1) * (fderiv ℝ η p (0, 1)) ^ 2) ≤
      max Mw 0 * (5 * max M1 0 + (4 * Lam + 1) * max M2 0)
    refine mul_le_mul h1 (add_le_add (by linarith only [h2])
      (mul_le_mul (by linarith only [hap.2]) h3 (sq_nonneg _) (by linarith only [hLamPos])))
      (by positivity) (le_max_right _ _)
  have hAEIneq : ∀ᵐ p ∂volume.restrict B, (1 / 2 : ℝ) * LHS_fn p ≤ RHS_w p + (LHS_fn p + (w p - c) * H_grad p) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBallSubΩ haBnd] with p hap
    have ha0 : 0 ≤ a p := (hlam.trans_le hap.1).le
    dsimp only [LHS_fn, RHS_w, H_grad]
    have hSq1 : 0 ≤ (η p * g_t p + 2 * (w p - c) * fderiv ℝ η p (1, 0)) ^ 2 := sq_nonneg _
    have hSq2 : 0 ≤ a p * (η p * g_y p + 2 * (w p - c) * fderiv ℝ η p (0, 1)) ^ 2 := mul_nonneg ha0 (sq_nonneg _)
    have hSq3 : 0 ≤ (w p - c) ^ 2 * (fderiv ℝ η p (1, 0)) ^ 2 := by positivity
    have hSq4 : 0 ≤ (w p - c) ^ 2 * (fderiv ℝ η p (0, 1)) ^ 2 := by positivity
    have hSq5 : 0 ≤ a p * ((w p - c) ^ 2 * (fderiv ℝ η p (0, 1)) ^ 2) := mul_nonneg ha0 hSq4
    nlinarith only [hSq1, hSq2, hSq3, hSq4, hSq5]
  have hIntIneq : (1 / 2 : ℝ) * (∫ p in B, LHS_fn p) ≤ ∫ p in B, RHS_w p := by
    have hIntLW : IntegrableOn (fun p => LHS_fn p + (w p - c) * H_grad p) B := hIntLHS.add hIntW
    have hIntRLW : IntegrableOn (fun p => RHS_w p + (LHS_fn p + (w p - c) * H_grad p)) B := hIntRHS.add hIntLW
    have h1 := integral_mono_ae (hIntLHS.const_mul (1 / 2)) hIntRLW hAEIneq
    rw [integral_const_mul, integral_add hIntRHS hIntLW, integral_add hIntLHS hIntW] at h1
    have hLHSEq : (∫ p in B, LHS_fn p) = (∫ p in B, (η p) ^ 2 * g_t p * g_t p) + (∫ p in B, (η p) ^ 2 * (a p * g_y p) * g_y p) := by
      rw [← integral_add hIntL1 hIntL2]
      exact setIntegral_congr_fun measurableSet_ball fun p _ => by dsimp only [LHS_fn]; ring
    linarith only [h1, hLHSEq, hExact0]
  -- Lower bound `∫_B LHS_fn ≥ min 1 lam * ∫_{ball p₀ r} (g_t² + g_y²)`:
  have hLow : min 1 lam * (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤ ∫ p in B, LHS_fn p := by
    have hSub : Metric.ball p₀ r ⊆ B := Metric.ball_subset_ball hrR.le
    have hNN : ∀ᵐ p ∂volume.restrict B, 0 ≤ LHS_fn p := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBallSubΩ haBnd] with p hap
      have ha0 : 0 ≤ a p := (hlam.trans_le hap.1).le
      dsimp only [LHS_fn]; positivity
    have hMonoSet : (∫ p in Metric.ball p₀ r, LHS_fn p) ≤ ∫ p in B, LHS_fn p :=
      setIntegral_mono_set hIntLHS hNN (Eventually.of_forall hSub)
    have hIntG : IntegrableOn (fun p => (g_t p) ^ 2 + (g_y p) ^ 2) (Metric.ball p₀ r) :=
      (hgtLpB.integrable_sq.add hgyLpB.integrable_sq).mono_measure (Measure.restrict_mono hSub le_rfl)
    rw [← integral_const_mul]
    refine (integral_mono_ae (hIntG.const_mul (min 1 lam)) (hIntLHS.mono_set hSub) ?_).trans hMonoSet
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset (hSub.trans hBallSubΩ) haBnd] with p hp hap
    dsimp only [LHS_fn, η]
    rw [cubicCutoff2D_eq_one p₀ (Metric.ball_subset_closedBall hp), one_pow, one_mul]
    have h1 : min 1 lam ≤ 1 := min_le_left _ _
    have h2 : min 1 lam ≤ a p := (min_le_right _ _).trans hap.1
    nlinarith only [h1, h2, sq_nonneg (g_t p), sq_nonneg (g_y p)]
  -- Upper bound `∫_B RHS_w ≤ (40 * max 1 Lam / (R - r)²) * ∫_{B \ ball p₀ r} (w - c)²`:
  have hUpW : (∫ p in B, RHS_w p) ≤
      (40 * max 1 Lam / (R - r) ^ 2) * (∫ p in B \ Metric.ball p₀ r, (w p - c) ^ 2) := by
    have hEqAnn : (∫ p in B, RHS_w p) = ∫ p in B \ Metric.ball p₀ r, RHS_w p := by
      have hDisj : Disjoint (Metric.ball p₀ r) (B \ Metric.ball p₀ r) := disjoint_sdiff_self_right
      have hU := setIntegral_union hDisj (measurableSet_ball.diff measurableSet_ball)
        (hIntRHS.mono_set (Metric.ball_subset_ball hrR.le)) (hIntRHS.mono_set diff_subset)
      rw [Set.union_diff_cancel (Metric.ball_subset_ball hrR.le)] at hU
      have hZeroIn : (∫ p in Metric.ball p₀ r, RHS_w p) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun p hp => by
          have hd0 : fderiv ℝ η p = 0 := (cubicCutoff2D_fderiv_bounds p₀ hr hrR' p).2.2 hp
          dsimp only [RHS_w]; simp [hd0]
      linarith only [hU, hZeroIn]
    rw [hEqAnn, ← integral_const_mul]
    have hIntW2 : IntegrableOn (fun p => (w p - c) ^ 2) (B \ Metric.ball p₀ r) :=
      ((((hwCont.mono hClosSub).sub continuousOn_const).pow 2).integrableOn_compact
        (isCompact_closedBall p₀ R)).mono_set (diff_subset.trans Metric.ball_subset_closedBall)
    refine integral_mono_ae (hIntRHS.mono_set diff_subset) (hIntW2.const_mul _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
      ae_restrict_of_ae_restrict_of_subset (diff_subset.trans hBallSubΩ) haBnd] with p _ hap
    have hDer := cubicCutoff2D_fderiv_bounds p₀ hr hrR' p
    have hDiffEq : R' - r = (3 / 4 : ℝ) * (R - r) := by dsimp only [R']; ring
    have hDerB : (3 / 2 : ℝ) / (R' - r) = 2 / (R - r) := by rw [hDiffEq]; field_simp [(sub_pos.mpr hrR).ne']; ring
    rw [hDerB] at hDer
    have hSq1 : (fderiv ℝ η p (1, 0)) ^ 2 ≤ 4 / (R - r) ^ 2 := by
      have h1 : |fderiv ℝ η p (1, 0)| ^ 2 ≤ (2 / (R - r)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDer.1 2
      rw [sq_abs, div_pow] at h1; norm_num at h1; exact h1
    have hSq2 : (fderiv ℝ η p (0, 1)) ^ 2 ≤ 4 / (R - r) ^ 2 := by
      have h1 : |fderiv ℝ η p (0, 1)| ^ 2 ≤ (2 / (R - r)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hDer.2.1 2
      rw [sq_abs, div_pow] at h1; norm_num at h1; exact h1
    have hComb : 5 * (fderiv ℝ η p (1, 0)) ^ 2 + (4 * a p + 1) * (fderiv ℝ η p (0, 1)) ^ 2 ≤ 40 * max 1 Lam / (R - r) ^ 2 := by
      have h1 : 5 * (fderiv ℝ η p (1, 0)) ^ 2 ≤ 5 * (4 / (R - r) ^ 2) := by linarith only [hSq1]
      have h2 : (4 * a p + 1) * (fderiv ℝ η p (0, 1)) ^ 2 ≤ (4 * Lam + 1) * (4 / (R - r) ^ 2) :=
        mul_le_mul (by linarith only [hap.2]) hSq2 (sq_nonneg _) (by linarith only [hLamPos])
      have hP : 0 ≤ 4 / (R - r) ^ 2 := by positivity
      have hLe : 5 + (4 * Lam + 1) ≤ 10 * max 1 Lam := by linarith only [le_max_left 1 Lam, le_max_right 1 Lam]
      have hMul := mul_le_mul_of_nonneg_right hLe hP
      linarith only [h1, h2, hMul, show 10 * max 1 Lam * (4 / (R - r) ^ 2) = 40 * max 1 Lam / (R - r) ^ 2 by ring]
    dsimp only [RHS_w]; rw [mul_comm ((w p - c) ^ 2)]
    exact mul_le_mul_of_nonneg_right hComb (sq_nonneg _)
  have hComb : min 1 lam * (∫ p in Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) ≤
      (80 * max 1 Lam / (R - r) ^ 2) * (∫ p in B \ Metric.ball p₀ r, (w p - c) ^ 2) := by
    have h2W : 2 * ((40 * max 1 Lam / (R - r) ^ 2) * (∫ p in B \ Metric.ball p₀ r, (w p - c) ^ 2)) =
        (80 * max 1 Lam / (R - r) ^ 2) * (∫ p in B \ Metric.ball p₀ r, (w p - c) ^ 2) := by ring
    linarith only [hLow, hIntIneq, hUpW, h2W]
  exact ((le_div_iff₀' hMinPos).mpr hComb).trans_eq (by ring)

/-- **Weak 2D Square-Annulus Poincaré Inequality** (for continuous `w` with weak `L²` partials `(g_t, g_y)`):
there exists `c : ℝ` (namely the annulus average of `w`) such that
`∫_{ball p₀ (2r) \ ball p₀ r} (w - c)² ≤ 6400 * r² * ∫_{ball p₀ (2r) \ ball p₀ r} (g_t² + g_y²)`. -/
lemma weak_sqAnnulus_poincare_2d {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hClosSub : Metric.closedBall p₀ (2 * r) ⊆ Ω)
    {w g_t g_y : ℝ × ℝ → ℝ} (hwCont : ContinuousOn w Ω)
    (hgtLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp g_t 2 (volume.restrict K))
    (hgyLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp g_y 2 (volume.restrict K))
    (hWeakDt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, g_t p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p (1, 0)))
    (hWeakDy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p (0, 1))) :
    ∃ c : ℝ,
      (∫ p in Metric.ball p₀ (2 * r) \ Metric.ball p₀ r, (w p - c) ^ 2) ≤
        6400 * r ^ 2 * (∫ p in Metric.ball p₀ (2 * r) \ Metric.ball p₀ r, ((g_t p) ^ 2 + (g_y p) ^ 2)) := by
  -- Find `R_pad > 2 * r` with `closedBall p₀ R_pad ⊆ Ω` (from compactness of `closedBall p₀ (2 * r)` in open `Ω`)!
  obtain ⟨δ, hδPos, hPadSub⟩ : ∃ δ > 0, Metric.closedBall p₀ (2 * r + 2 * δ) ⊆ Ω := by
    have hCov : ∀ p ∈ Metric.closedBall p₀ (2 * r), ∃ s > 0, Metric.closedBall p (2 * s) ⊆ Ω := fun p hp => by
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hΩ p (hClosSub hp)
      exact ⟨s / 4, by positivity, (Metric.closedBall_subset_ball (by linarith only [hs])).trans hsub⟩
    choose s_p hspPos hspSub using hCov
    obtain ⟨S, hS⟩ := (isCompact_closedBall p₀ (2 * r)).elim_finite_subcover
      (fun p : Metric.closedBall p₀ (2 * r) => Metric.ball p.1 (s_p p.1 p.2))
      (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hspPos p hp)⟩)
    have hSne : S.Nonempty := by
      obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hS (Metric.mem_closedBall_self (by positivity)))
      exact ⟨q, hqS⟩
    obtain ⟨q₀, hq₀S, hq₀Min⟩ := S.exists_min_image (fun q => s_p q.1 q.2) hSne
    refine ⟨s_p q₀.1 q₀.2 / 2, half_pos (hspPos q₀.1 q₀.2), fun x hx => ?_⟩
    -- Project `x` radially onto `closedBall p₀ (2 * r)` (in `L^∞` norm, coordinatewise clamp!):
    let y : ℝ × ℝ := (max (p₀.1 - 2 * r) (min x.1 (p₀.1 + 2 * r)), max (p₀.2 - 2 * r) (min x.2 (p₀.2 + 2 * r)))
    have hyMem : y ∈ Metric.closedBall p₀ (2 * r) := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
      dsimp only [y]
      exact ⟨⟨by linarith only [le_max_left (p₀.1 - 2 * r) (min x.1 (p₀.1 + 2 * r))],
              by linarith only [max_le (show p₀.1 - 2 * r ≤ p₀.1 + 2 * r by linarith only [hr]) (min_le_right x.1 (p₀.1 + 2 * r))]⟩,
             ⟨by linarith only [le_max_left (p₀.2 - 2 * r) (min x.2 (p₀.2 + 2 * r))],
              by linarith only [max_le (show p₀.2 - 2 * r ≤ p₀.2 + 2 * r by linarith only [hr]) (min_le_right x.2 (p₀.2 + 2 * r))]⟩⟩
    have hDistXY : dist x y ≤ s_p q₀.1 q₀.2 := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hx
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
      have hClamp (a b c d : ℝ) (hcd : 0 ≤ d) (hlo : c - b - d ≤ a) (hhi : a ≤ c + b + d) (hb : 0 ≤ b) :
          -d ≤ a - max (c - b) (min a (c + b)) ∧ a - max (c - b) (min a (c + b)) ≤ d := by
        rcases le_total a (c - b) with h1 | h1
        · rw [min_eq_left (by linarith only [h1, hb]), max_eq_left h1]; exact ⟨by linarith only [hlo], by linarith only [h1, hcd]⟩
        · rcases le_total a (c + b) with h2 | h2
          · rw [min_eq_left h2, max_eq_right h1]; exact ⟨by linarith only [hcd], by linarith only [hcd]⟩
          · rw [min_eq_right h2, max_eq_right (by linarith only [hb])]; exact ⟨by linarith only [h2, hcd], by linarith only [hhi]⟩
      dsimp only [y]
      have hs0 : 0 ≤ s_p q₀.1 q₀.2 := (hspPos q₀.1 q₀.2).le
      have h1 := hClamp x.1 (2 * r) p₀.1 (s_p q₀.1 q₀.2) hs0 (by linarith only [hx.1.1]) (by linarith only [hx.1.2]) (by linarith only [hr])
      have h2 := hClamp x.2 (2 * r) p₀.2 (s_p q₀.1 q₀.2) hs0 (by linarith only [hx.2.1]) (by linarith only [hx.2.2]) (by linarith only [hr])
      exact ⟨h1, h2⟩
    obtain ⟨q, hqS, hyq⟩ := Set.mem_iUnion₂.mp (hS hyMem)
    refine hspSub q.1 q.2 ?_
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hyq
    have hLe := hq₀Min q hqS
    calc dist x q.1 ≤ dist x y + dist y q.1 := dist_triangle _ _ _
      _ ≤ s_p q₀.1 q₀.2 + s_p q.1 q.2 := add_le_add hDistXY hyq.le
      _ ≤ 2 * s_p q.1 q.2 := by linarith only [hLe]
  let A := Metric.ball p₀ (2 * r) \ Metric.ball p₀ r
  have hAMeas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hAFin : volume A ≠ ⊤ := ((measure_mono diff_subset).trans_lt MeasureTheory.measure_ball_lt_top).ne
  have hAVolPos : 0 < volume.real A := by
    have hDisj : Disjoint (Metric.ball p₀ r) A := disjoint_sdiff_self_right
    have hU := measureReal_union (μ := volume) hDisj hAMeas
    rw [Set.union_diff_cancel (Metric.ball_subset_ball (by linarith only [hr])),
      volume_real_sqBall p₀ (by positivity), volume_real_sqBall p₀ hr] at hU
    nlinarith only [hU, hr]
  let B := Metric.ball p₀ (2 * r + 2 * δ)
  have hwLpB : MemLp w 2 (volume.restrict B) := by
    haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ (2 * r + 2 * δ)).image_of_continuousOn (hwCont.mono hPadSub).norm).bddAbove
    refine MemLp.of_bound (((hwCont.mono hPadSub).aestronglyMeasurable measurableSet_closedBall).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)) (max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    exact (hM ⟨p, Metric.ball_subset_closedBall hp, rfl⟩).trans (le_max_left M 0)
  have hgtLpB : MemLp g_t 2 (volume.restrict B) :=
    (hgtLp _ (isCompact_closedBall p₀ (2 * r + 2 * δ)) hPadSub).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have hgyLpB : MemLp g_y 2 (volume.restrict B) :=
    (hgyLp _ (isCompact_closedBall p₀ (2 * r + 2 * δ)) hPadSub).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  let w₀ := B.indicator w
  let gt₀ := B.indicator g_t
  let gy₀ := B.indicator g_y
  have hgt₀Lp : MemLp gt₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgtLpB
  have hgy₀Lp : MemLp gy₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgyLpB
  let φ_k (k : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
    ⟨δ / (4 * ((k + 2 : ℕ) : ℝ)), δ / (2 * ((k + 2 : ℕ) : ℝ)), by positivity,
      by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδPos, (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]⟩
  have hφkRad (k : ℕ) : (φ_k k).rOut < δ := by
    change δ / (2 * ((k + 2 : ℕ) : ℝ)) < δ
    have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    exact div_lt_self hδPos (by linarith only [h2])
  have hφkTend0 : Tendsto (fun k => (φ_k k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => δ / (2 * ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0)
    have hEq : (fun k : ℕ => δ / (2 * ((k + 2 : ℕ) : ℝ))) = fun k : ℕ => (δ / 2) / ((k + 2 : ℕ) : ℝ) := funext fun k => by ring
    rw [hEq]; exact (tendsto_const_div_atTop_nhds_zero_nat (δ / 2)).comp (tendsto_add_atTop_nat 2)
  -- For each `k`, `sqAnnulus_poincare_2d` on `w_k := prodMollify (φ_k k) w₀` with its annulus average `avg_k`:
  let avg (f : ℝ × ℝ → ℝ) : ℝ := (volume.real A)⁻¹ * ∫ p in A, f p
  have hPoinK (k : ℕ) :
      (∫ p in A, (prodMollify (φ_k k) w₀ p - avg (prodMollify (φ_k k) w₀)) ^ 2) ≤
        6400 * r ^ 2 * (∫ p in A, ((prodMollify (φ_k k) gt₀ p) ^ 2 + (prodMollify (φ_k k) gy₀ p) ^ 2)) := by
    obtain ⟨hwkCD, hwkFD⟩ := weak_mollify_fderiv hδPos (by linarith only [hr, hδPos]) hPadSub
      hwLpB hgtLpB hgyLpB hWeakDt hWeakDy (φ_k k) (hφkRad k)
    obtain ⟨c_k, hcK⟩ := sqAnnulus_poincare_2d isOpen_univ hr (Set.subset_univ _)
      (hwkCD.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    -- Annulus average minimizes `c ↦ ∫_A (w_k - c)²`:
    have hContWk : Continuous (prodMollify (φ_k k) w₀) := hwkCD.continuous
    have hIw : IntegrableOn (prodMollify (φ_k k) w₀) A :=
      (hContWk.continuousOn.integrableOn_compact (isCompact_closedBall p₀ (2 * r))).mono_set
        (diff_subset.trans Metric.ball_subset_closedBall)
    have hIw2 : IntegrableOn (fun p => (prodMollify (φ_k k) w₀ p) ^ 2) A :=
      ((hContWk.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall p₀ (2 * r))).mono_set
        (diff_subset.trans Metric.ball_subset_closedBall)
    have hAvgMin : (∫ p in A, (prodMollify (φ_k k) w₀ p - avg (prodMollify (φ_k k) w₀)) ^ 2) ≤
        ∫ p in A, (prodMollify (φ_k k) w₀ p - c_k) ^ 2 := by
      have hExp (a : ℝ) : (∫ p in A, (prodMollify (φ_k k) w₀ p - a) ^ 2) =
          (∫ p in A, (prodMollify (φ_k k) w₀ p) ^ 2) - 2 * a * (∫ p in A, prodMollify (φ_k k) w₀ p) +
            a ^ 2 * volume.real A := by
        have h1 : (fun p => (prodMollify (φ_k k) w₀ p - a) ^ 2) =
            fun p => ((prodMollify (φ_k k) w₀ p) ^ 2 - (2 * a) * prodMollify (φ_k k) w₀ p) + a ^ 2 :=
          funext fun p => by ring
        have hSubI : IntegrableOn (fun p => (prodMollify (φ_k k) w₀ p) ^ 2 - (2 * a) * prodMollify (φ_k k) w₀ p) A :=
          hIw2.sub (hIw.const_mul _)
        rw [h1, integral_add hSubI (integrableOn_const hAFin),
          integral_sub hIw2 (hIw.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul]; ring
      rw [hExp (avg _), hExp c_k]
      have hAvgEq : (∫ p in A, prodMollify (φ_k k) w₀ p) = avg (prodMollify (φ_k k) w₀) * volume.real A := by
        dsimp only [avg]; field_simp [hAVolPos.ne']
      rw [hAvgEq]
      nlinarith only [hAVolPos, sq_nonneg (avg (prodMollify (φ_k k) w₀) - c_k)]
    refine (hAvgMin.trans hcK).trans_eq ?_
    congr 1
    refine setIntegral_congr_fun hAMeas fun q hq => ?_
    have hqIn : q ∈ Metric.ball p₀ (2 * r + 2 * δ - δ) :=
      Metric.ball_subset_ball (by linarith only [hδPos]) hq.1
    rw [(hwkFD q hqIn).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    rfl
  -- Pass `k → ∞`: LHS `→ ∫_A (w - avg w)²` by uniform convergence on `closedBall p₀ (2r)`,
  -- and RHS `→ 6400 r² ∫_A (g_t² + g_y²)` by `prodMollify_L2_tendsto`!
  have hLimLHS : Tendsto (fun k => ∫ p in A, (prodMollify (φ_k k) w₀ p - avg (prodMollify (φ_k k) w₀)) ^ 2)
      atTop (𝓝 (∫ p in A, (w p - avg w) ^ 2)) := by
    have hwUnif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ q ∈ Metric.closedBall p₀ (2 * r),
        |prodMollify (φ_k k) w₀ q - w q| ≤ ε := by
      intro ε hε
      have hUC := (isCompact_closedBall p₀ (2 * r + 2 * δ)).uniformContinuousOn_of_continuous (hwCont.mono hPadSub)
      obtain ⟨η, hηPos, hη⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφkTend0) (min η δ) (lt_min hηPos hδPos)
      refine ⟨N, fun k hk q hq => ?_⟩
      have hOutLt : (φ_k k).rOut < min η δ := by
        have h1 := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (φ_k k).rOut_pos] at h1
      have hqB : q ∈ B := Metric.closedBall_subset_ball (by linarith only [hδPos]) hq
      have hDist := (φ_k k).dist_normed_convolution_le (μ := volume) (g := w₀) (x₀ := q) (ε := ε)
        ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hwLpB).aestronglyMeasurable fun y hy => by
          have hyB : y ∈ B := by
            rw [Metric.mem_ball] at hy ⊢; rw [Metric.mem_closedBall] at hq
            calc dist y p₀ ≤ dist y q + dist q p₀ := dist_triangle _ _ _
              _ < (φ_k k).rOut + 2 * r := add_lt_add_of_lt_of_le hy hq
              _ < 2 * r + 2 * δ := by linarith only [hOutLt.trans_le (min_le_right _ _), hδPos]
          dsimp only [w₀]; rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hqB]
          exact (hη y (Metric.ball_subset_closedBall hyB) q (Metric.ball_subset_closedBall hqB)
            ((Metric.mem_ball.mp hy).trans (hOutLt.trans_le (min_le_left _ _)))).le
      dsimp only [prodMollify, w₀] at hDist ⊢
      rwa [Set.indicator_of_mem hqB, Real.dist_eq] at hDist
    have hIntW : IntegrableOn w A :=
      ((hwCont.mono hClosSub).integrableOn_compact (isCompact_closedBall p₀ (2 * r))).mono_set
        (diff_subset.trans Metric.ball_subset_closedBall)
    have hIntW2 : IntegrableOn (fun p => (w p) ^ 2) A :=
      (((hwCont.mono hClosSub).pow 2).integrableOn_compact (isCompact_closedBall p₀ (2 * r))).mono_set
        (diff_subset.trans Metric.ball_subset_closedBall)
    have hIntDiffW : IntegrableOn (fun p => (w p - avg w) ^ 2) A :=
      ((((hwCont.mono hClosSub).sub continuousOn_const).pow 2).integrableOn_compact
        (isCompact_closedBall p₀ (2 * r))).mono_set (diff_subset.trans Metric.ball_subset_closedBall)
    obtain ⟨Mw, hMw⟩ := ((isCompact_closedBall p₀ (2 * r)).image_of_continuousOn (hwCont.mono hClosSub).norm).bddAbove
    let M0 := max Mw 0 + 1
    have hM0Pos : 0 < M0 := by dsimp only [M0]; linarith only [le_max_right Mw 0]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let VA := volume.real A + 1
    have hVAPos : 0 < VA := by dsimp only [VA]; linarith only [hAVolPos]
    let η := min 1 (ε / (16 * (M0 + 1) * VA))
    have hηPos : 0 < η := lt_min zero_lt_one (by positivity)
    obtain ⟨N, hN⟩ := hwUnif η hηPos
    refine ⟨N, fun k hk => ?_⟩
    have hContWk : Continuous (prodMollify (φ_k k) w₀) :=
      (φ_k k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ_k k).continuous_normed (((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hwLpB).locallyIntegrable one_le_two)
    have hIntWk : IntegrableOn (prodMollify (φ_k k) w₀) A :=
      (hContWk.continuousOn.integrableOn_compact (isCompact_closedBall p₀ (2 * r))).mono_set
        (diff_subset.trans Metric.ball_subset_closedBall)
    have hIntDiffK : IntegrableOn (fun p => (prodMollify (φ_k k) w₀ p - avg (prodMollify (φ_k k) w₀)) ^ 2) A :=
      (((hContWk.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall p₀ (2 * r))).mono_set
        (diff_subset.trans Metric.ball_subset_closedBall)
    have hAvgDiff : |avg (prodMollify (φ_k k) w₀) - avg w| ≤ η := by
      dsimp only [avg]
      rw [← mul_sub, ← integral_sub hIntWk hIntW, abs_mul, abs_of_pos (inv_pos.mpr hAVolPos), ← Real.norm_eq_abs]
      have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hIntWk.sub hIntW).norm (g := fun _ => η) (integrableOn_const (hs := hAFin)) hAMeas fun p hp => by
          dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]; exact hN k hk p (Metric.ball_subset_closedBall hp.1))
      rw [setIntegral_const, smul_eq_mul] at h1
      calc (volume.real A)⁻¹ * ‖∫ p in A, (prodMollify (φ_k k) w₀ p - w p)‖
          ≤ (volume.real A)⁻¹ * (volume.real A * η) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hAVolPos.le)
        _ = η := by field_simp [hAVolPos.ne']
    have hAvgBnd : |avg w| ≤ M0 := by
      dsimp only [avg]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hAVolPos), ← Real.norm_eq_abs]
      have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hIntW.norm (g := fun _ => M0) (integrableOn_const (hs := hAFin)) hAMeas fun p hp =>
          (hMw ⟨p, Metric.ball_subset_closedBall hp.1, rfl⟩).trans (by dsimp only [M0]; linarith only [le_max_left Mw 0]))
      rw [setIntegral_const, smul_eq_mul] at h1
      calc (volume.real A)⁻¹ * ‖∫ p in A, w p‖
          ≤ (volume.real A)⁻¹ * (volume.real A * M0) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hAVolPos.le)
        _ = M0 := by field_simp [hAVolPos.ne']
    rw [Real.dist_eq, ← integral_sub hIntDiffK hIntDiffW, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
    have hLe := setIntegral_mono_on (hIntDiffK.sub hIntDiffW).norm (g := fun _ => ε / (2 * VA)) (integrableOn_const (hs := hAFin)) hAMeas fun p hp => by
      have hpC : p ∈ Metric.closedBall p₀ (2 * r) := Metric.ball_subset_closedBall hp.1
      have hwp : |w p| ≤ M0 := (hMw ⟨p, hpC, rfl⟩).trans (by dsimp only [M0]; linarith only [le_max_left Mw 0])
      let a := prodMollify (φ_k k) w₀ p - avg (prodMollify (φ_k k) w₀)
      let b := w p - avg w
      have hDiff : |a - b| ≤ 2 * η := by
        have hEq : a - b = (prodMollify (φ_k k) w₀ p - w p) - (avg (prodMollify (φ_k k) w₀) - avg w) := by dsimp only [a, b]; ring
        rw [hEq]; exact (abs_sub _ _).trans (by linarith only [hN k hk p hpC, hAvgDiff])
      have hSum : |a + b| ≤ 4 * (M0 + 1) := by
        have hEq : a + b = ((prodMollify (φ_k k) w₀ p - w p) - (avg (prodMollify (φ_k k) w₀) - avg w)) +
            (2 * w p - 2 * avg w) := by dsimp only [a, b]; ring
        rw [hEq]
        have hη1 : η ≤ 1 := min_le_left _ _
        have hB1 : |(prodMollify (φ_k k) w₀ p - w p) - (avg (prodMollify (φ_k k) w₀) - avg w)| ≤ 2 :=
          (abs_sub _ _).trans (by linarith only [hN k hk p hpC, hAvgDiff, hη1])
        have hB2 : |2 * w p - 2 * avg w| ≤ 4 * M0 := by
          have := abs_sub (2 * w p) (2 * avg w); rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos] at this; linarith only [this, hwp, hAvgBnd]
        exact (abs_add_le _ _).trans (by linarith only [hB1, hB2, hM0Pos])
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs]
      change |a ^ 2 - b ^ 2| ≤ _
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
      calc |a - b| * |a + b| ≤ (2 * η) * (4 * (M0 + 1)) := mul_le_mul hDiff hSum (abs_nonneg _) (by positivity)
        _ = 8 * (M0 + 1) * η := by ring
        _ ≤ 8 * (M0 + 1) * (ε / (16 * (M0 + 1) * VA)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / (2 * VA) := by field_simp [(by linarith only [hM0Pos] : M0 + 1 ≠ 0), hVAPos.ne']; ring
    rw [setIntegral_const, smul_eq_mul] at hLe
    have hLt : volume.real A * (ε / (2 * VA)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; dsimp only [VA]; nlinarith only [hε, hAVolPos]
    exact hLe.trans_lt hLt
  have hSqTend {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict B)) :
      Tendsto (fun k => ∫ p in A, (prodMollify (φ_k k) (B.indicator f) p) ^ 2)
        atTop (𝓝 (∫ p in A, (f p) ^ 2)) := by
    have hf₀Lp : MemLp (B.indicator f) 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf
    have hLim0 := prodMollify_L2_tendsto hφkTend0 hf₀Lp
    have hfA : MemLp f 2 (volume.restrict A) := hf.mono_measure (Measure.restrict_mono (diff_subset.trans (Metric.ball_subset_ball (by linarith only [hδPos]))) le_rfl)
    have hN0 : 0 ≤ ∫ p in A, (f p) ^ 2 := setIntegral_nonneg hAMeas fun _ _ => sq_nonneg _
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D := 2 * Real.sqrt (∫ p in A, (f p) ^ 2) + 2
    have hDPos : 0 < D := by dsimp only [D]; linarith only [Real.sqrt_nonneg (∫ p in A, (f p) ^ 2)]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hLim0) ((min 1 (ε / (2 * D))) ^ 2) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have hMkA : MemLp (prodMollify (φ_k k) (B.indicator f)) 2 (volume.restrict A) :=
      (prodMollify_L2_contraction (φ_k k) hf₀Lp).1.restrict A
    have hDiffLe : (∫ p in A, (prodMollify (φ_k k) (B.indicator f) p - f p) ^ 2) ≤
        ∫ p : ℝ × ℝ, (prodMollify (φ_k k) (B.indicator f) p - B.indicator f p) ^ 2 := by
      have hAsubB : A ⊆ B := diff_subset.trans (Metric.ball_subset_ball (by linarith only [hδPos]))
      have hEqA : (∫ p in A, (prodMollify (φ_k k) (B.indicator f) p - f p) ^ 2) =
          ∫ p in A, (prodMollify (φ_k k) (B.indicator f) p - B.indicator f p) ^ 2 :=
        setIntegral_congr_fun hAMeas fun p hp => by rw [Set.indicator_of_mem (hAsubB hp)]
      rw [hEqA]
      exact setIntegral_le_integral (((prodMollify_L2_contraction (φ_k k) hf₀Lp).1.sub hf₀Lp).integrable_sq)
        (Eventually.of_forall fun _ => sq_nonneg _)
    have hSmall : (∫ p : ℝ × ℝ, (prodMollify (φ_k k) (B.indicator f) p - B.indicator f p) ^ 2) <
        (min 1 (ε / (2 * D))) ^ 2 := by
      have h1 := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    have hNormDiff : ‖hMkA.toLp _ - hfA.toLp f‖ ≤ min 1 (ε / (2 * D)) := by
      have hEq : ‖hMkA.toLp _ - hfA.toLp f‖ = Real.sqrt (∫ p in A, (prodMollify (φ_k k) (B.indicator f) p - f p) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [(hMkA.sub hfA).coeFn_toLp, Lp.coeFn_sub (hMkA.toLp _) (hfA.toLp f),
          hMkA.coeFn_toLp, hfA.coeFn_toLp] with p _ hSub h1 h2
        rw [RCLike.inner_apply, conj_trivial, hSub, Pi.sub_apply, h1, h2, sq]
      rw [hEq]
      have h1 := Real.sqrt_le_sqrt (hDiffLe.trans hSmall.le)
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hEq1 : (∫ p in A, (prodMollify (φ_k k) (B.indicator f) p) ^ 2) = ‖hMkA.toLp _‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hMkA.coeFn_toLp] with p hp; rw [RCLike.inner_apply, conj_trivial, hp, sq]
    have hEq2 : (∫ p in A, (f p) ^ 2) = ‖hfA.toLp f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hfA.coeFn_toLp] with p hp; rw [RCLike.inner_apply, conj_trivial, hp, sq]
    rw [Real.dist_eq, hEq1, hEq2, show ‖hMkA.toLp _‖ ^ 2 - ‖hfA.toLp f‖ ^ 2 =
      (‖hMkA.toLp _‖ - ‖hfA.toLp f‖) * (‖hMkA.toLp _‖ + ‖hfA.toLp f‖) by ring, abs_mul]
    have hSubN : |‖hMkA.toLp _‖ - ‖hfA.toLp f‖| ≤ min 1 (ε / (2 * D)) :=
      (abs_norm_sub_norm_le _ _).trans hNormDiff
    have hSumN : |‖hMkA.toLp _‖ + ‖hfA.toLp f‖| ≤ D := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : ‖hMkA.toLp _‖ ≤ ‖hfA.toLp f‖ + 1 := by
        have := (abs_le.mp (hSubN.trans (min_le_left _ _))).2; linarith only [this]
      have h2 : ‖hfA.toLp f‖ = Real.sqrt (∫ p in A, (f p) ^ 2) := by rw [hEq2, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [D]; linarith only [h1, h2]
    calc |‖hMkA.toLp _‖ - ‖hfA.toLp f‖| * |‖hMkA.toLp _‖ + ‖hfA.toLp f‖|
        ≤ (ε / (2 * D)) * D := mul_le_mul (hSubN.trans (min_le_right _ _)) hSumN (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hDPos.ne']
      _ < ε := half_lt_self hε
  have hLimRHS : Tendsto (fun k => 6400 * r ^ 2 * (∫ p in A, ((prodMollify (φ_k k) gt₀ p) ^ 2 + (prodMollify (φ_k k) gy₀ p) ^ 2)))
      atTop (𝓝 (6400 * r ^ 2 * (∫ p in A, ((g_t p) ^ 2 + (g_y p) ^ 2)))) := by
    have hSplitK (k : ℕ) : (∫ p in A, ((prodMollify (φ_k k) gt₀ p) ^ 2 + (prodMollify (φ_k k) gy₀ p) ^ 2)) =
        (∫ p in A, (prodMollify (φ_k k) gt₀ p) ^ 2) + (∫ p in A, (prodMollify (φ_k k) gy₀ p) ^ 2) :=
      integral_add ((prodMollify_L2_contraction (φ_k k) hgt₀Lp).1.restrict A).integrable_sq
        ((prodMollify_L2_contraction (φ_k k) hgy₀Lp).1.restrict A).integrable_sq
    have hAsubB : A ⊆ B := diff_subset.trans (Metric.ball_subset_ball (by linarith only [hδPos]))
    have hSplit0 : (∫ p in A, ((g_t p) ^ 2 + (g_y p) ^ 2)) =
        (∫ p in A, (g_t p) ^ 2) + (∫ p in A, (g_y p) ^ 2) :=
      integral_add (hgtLpB.integrable_sq.mono_measure (Measure.restrict_mono hAsubB le_rfl))
        (hgyLpB.integrable_sq.mono_measure (Measure.restrict_mono hAsubB le_rfl))
    simp_rw [hSplitK]; rw [hSplit0]
    exact ((hSqTend hgtLpB).add (hSqTend hgyLpB)).const_mul (6400 * r ^ 2)
  exact ⟨avg w, le_of_tendsto_of_tendsto hLimLHS hLimRHS (Eventually.of_forall hPoinK)⟩

set_option maxHeartbeats 600000 in
/-- **Weak 2D Widman Hole-Filling → Quantitative `L^∞` and `C^{0, α}` Regularity**:
for `IsWeakDivEllipticRHS Ω a 0 0 w g_t g_y` with merely measurable bounded `lam ≤ a ≤ Lam` a.e.
and continuous `w`, uniform energy `∫_{ball p R_pad} (g_t² + g_y²) ≤ E_tot` and `∫_{ball p R_pad} w² ≤ E_w0`
imply BOTH uniform `C^{0, α}` Hölder regularity AND a uniform `L^∞` bound on `U`! -/
theorem weak_widman_holder {Ω U : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {lam Lam R_pad E_tot E_w0 : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hRpad : 0 < R_pad)
    (hE : 0 ≤ E_tot) (hEw0 : 0 ≤ E_w0)
    (hPadSub : ∀ p ∈ U, Metric.closedBall p R_pad ⊆ Ω)
    {a w g_t g_y : ℝ × ℝ → ℝ}
    (haMeas : AEStronglyMeasurable a (volume.restrict Ω))
    (haBnd : ∀ᵐ p ∂volume.restrict Ω, lam ≤ a p ∧ a p ≤ Lam)
    (hwCont : ContinuousOn w Ω)
    (hPDE : IsWeakDivEllipticRHS Ω a (fun _ => 0) (fun _ => 0) w g_t g_y)
    (hEnergy : ∀ p ∈ U, (∫ q in Metric.ball p R_pad, ((g_t q) ^ 2 + (g_y q) ^ 2)) ≤ E_tot)
    (hL2W : ∀ p ∈ U, (∫ q in Metric.ball p R_pad, (w q) ^ 2) ≤ E_w0) :
    let α := widmanExp lam Lam
    let C := widmanConst lam Lam
    0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
    (∀ p ∈ U, |w p| ≤ C * Real.sqrt E_tot + (2 * R_pad)⁻¹ * Real.sqrt E_w0) ∧
    (∀ p ∈ U, ∀ q ∈ U, dist p q ≤ R_pad / 2 →
      |w p - w q| ≤ C * Real.sqrt E_tot * (dist p q / R_pad) ^ α) := by
  let K_c : ℝ := (80 * max 1 Lam / min 1 lam) * 6400
  let θ : ℝ := K_c / (1 + K_c)
  let α : ℝ := widmanExp lam Lam
  let β : ℝ := 2 * α
  let C : ℝ := widmanConst lam Lam
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hKcGe1 : 1 ≤ K_c := by
    dsimp only [K_c]
    have h1 : (80 : ℝ) ≤ 80 * max 1 Lam / min 1 lam := by
      rw [le_div_iff₀ hMinPos]; nlinarith only [le_max_left 1 Lam, min_le_left 1 lam]
    linarith only [h1]
  have hKcPos : 0 < K_c := zero_lt_one.trans_le hKcGe1
  have hθPos : 0 < θ := div_pos hKcPos (by linarith only [hKcPos])
  have hθLt1 : θ < 1 := (div_lt_one (by linarith only [hKcPos])).mpr (by linarith only [hKcPos])
  have hθGeHalf : 1 / 2 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ two_pos (by linarith only [hKcPos])]; linarith only [hKcGe1]
  have hθInvGt1 : 1 < θ⁻¹ := one_lt_inv_iff₀.mpr ⟨hθPos, hθLt1⟩
  have hθInvLe2 : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθPos two_pos]; norm_num; exact hθGeHalf
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hαPos : 0 < α := div_pos (Real.log_pos hθInvGt1) (by positivity)
  have hαLeHalf : α ≤ 1 / 2 := by
    dsimp only [α, widmanExp]
    have hL : Real.log θ⁻¹ ≤ Real.log 2 := Real.log_le_log (inv_pos.mpr hθPos) hθInvLe2
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [hL]
  have hβPos : 0 < β := by dsimp only [β]; linarith only [hαPos]
  have hTwoPowβ : (2 : ℝ) ^ (-β) = θ := by
    rw [Real.rpow_def_of_pos two_pos]
    have hArg : Real.log 2 * -β = Real.log θ := by
      have hαEq : α = Real.log θ⁻¹ / (2 * Real.log 2) := rfl
      change Real.log 2 * -(2 * α) = Real.log θ
      rw [hαEq, Real.log_inv]; field_simp [hLog2Pos.ne']
    rw [hArg, Real.exp_log hθPos]
  have hqrLt1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hαPos])
  have hCNN : 0 ≤ C := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg two_pos.le _))
    (sub_pos.mpr hqrLt1).le) (Real.sqrt_nonneg _)
  let K : ℝ := 8 * (2 : ℝ) ^ β * R_pad ^ (-β) * E_tot
  have hKNN : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg two_pos.le _))
    (Real.rpow_nonneg hRpad.le _)) hE
  -- Campanato bound on every `Metric.ball p r` (`p ∈ U`, `0 < r ≤ R_pad`):
  have hCamp (p : ℝ × ℝ) (hp : p ∈ U) (r : ℝ) (hr : 0 < r) (hrLe : r ≤ R_pad) :
      (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2) ≤ K * r ^ (2 + β) := by
    let G (q : ℝ × ℝ) : ℝ := (g_t q) ^ 2 + (g_y q) ^ 2
    let E (s : ℝ) : ℝ := ∫ q in Metric.ball p s, G q
    have hGIntPad : IntegrableOn G (Metric.ball p R_pad) :=
      ((hPDE.gt_memLp _ (isCompact_closedBall p R_pad) (hPadSub p hp)).integrable_sq.add
        (hPDE.gy_memLp _ (isCompact_closedBall p R_pad) (hPadSub p hp)).integrable_sq).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    have hEMono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ R_pad) : E s₁ ≤ E s₂ :=
      setIntegral_mono_set (hGIntPad.mono_set (Metric.ball_subset_ball hs₂))
        (Eventually.of_forall fun _ => by dsimp only [G]; positivity)
        (Eventually.of_forall fun _ h => Metric.ball_subset_ball hs h)
    have hHole (s : ℝ) (hs : 0 < s) (h2s : 2 * s ≤ R_pad) : E s ≤ θ * E (2 * s) := by
      have hClos2 : Metric.closedBall p (2 * s) ⊆ Ω := (Metric.closedBall_subset_closedBall h2s).trans (hPadSub p hp)
      obtain ⟨c, hcPoin⟩ := weak_sqAnnulus_poincare_2d hΩ hs hClos2 hwCont hPDE.gt_memLp hPDE.gy_memLp
        hPDE.weak_dt hPDE.weak_dy
      have hCacc := weak_caccioppoli_ball hΩ hs (by linarith only [hs] : s < 2 * s) hlam hLam hClos2
        haMeas haBnd hwCont hPDE c
      rw [show 2 * s - s = s by ring] at hCacc
      have hSplit : E (2 * s) = E s + ∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q := by
        dsimp only [E]
        have hU1 := setIntegral_union (s := Metric.ball p s) (t := Metric.ball p (2 * s) \ Metric.ball p s)
          disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
          (hGIntPad.mono_set (Metric.ball_subset_ball (by linarith only [hs, h2s])))
          (hGIntPad.mono_set (diff_subset.trans (Metric.ball_subset_ball h2s)))
        rwa [Set.union_diff_cancel (Metric.ball_subset_ball (by linarith only [hs]))] at hU1
      have hAnn : E s ≤ K_c * (E (2 * s) - E s) := by
        have h1 := hCacc.trans (mul_le_mul_of_nonneg_left hcPoin (by positivity))
        have hSimp : (80 * max 1 Lam / min 1 lam) / s ^ 2 *
            (6400 * s ^ 2 * ∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q) = K_c * (E (2 * s) - E s) := by
          dsimp only [K_c]; rw [show (∫ q in Metric.ball p (2 * s) \ Metric.ball p s, G q) = E (2 * s) - E s by linarith only [hSplit]]
          field_simp [hs.ne']
        linarith only [h1, hSimp]
      rw [show θ * E (2 * s) = (K_c * E (2 * s)) / (1 + K_c) by dsimp only [θ]; ring]
      exact (le_div_iff₀ (by linarith only [hKcPos])).mpr (by linarith only [hAnn])
    have hDyadic (k : ℕ) : E (R_pad / (2 : ℝ) ^ k) ≤ θ ^ k * E R_pad := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hPowPos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        have hStep := hHole (R_pad / (2 : ℝ) ^ (k + 1)) (div_pos hRpad hPowPos) (by
          rw [pow_succ, show 2 * (R_pad / ((2 : ℝ) ^ k * 2)) = R_pad / (2 : ℝ) ^ k by field_simp]
          exact div_le_self hRpad.le (one_le_pow₀ one_le_two))
        rw [pow_succ, show 2 * (R_pad / ((2 : ℝ) ^ k * 2)) = R_pad / (2 : ℝ) ^ k by field_simp] at hStep
        calc E (R_pad / (2 : ℝ) ^ (k + 1)) ≤ θ * E (R_pad / (2 : ℝ) ^ k) := hStep
          _ ≤ θ * (θ ^ k * E R_pad) := mul_le_mul_of_nonneg_left ih hθPos.le
          _ = θ ^ (k + 1) * E R_pad := by ring
    have hDecay : E r ≤ (2 : ℝ) ^ β * R_pad ^ (-β) * E_tot * r ^ β := by
      let x : ℝ := Real.log (R_pad / r) / Real.log 2
      have hxNN : 0 ≤ x := div_nonneg (Real.log_nonneg ((one_le_div hr).mpr hrLe)) hLog2Pos.le
      let k : ℕ := Nat.floor x
      have h2kLe : (2 : ℝ) ^ k ≤ R_pad / r := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
        have h1 : Real.log 2 * (k : ℝ) ≤ Real.log (R_pad / r) := by
          have := (le_div_iff₀ hLog2Pos).mp (Nat.floor_le hxNN); linarith only [this]
        exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos hRpad hr))
      have h2k1Gt : R_pad / r < (2 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
        have h1 : Real.log (R_pad / r) < Real.log 2 * ((k + 1 : ℕ) : ℝ) := by
          have := (div_lt_iff₀ hLog2Pos).mp (Nat.lt_floor_add_one x); push_cast; linarith only [this]
        exact (Real.exp_log (div_pos hRpad hr)).symm.trans_lt (Real.exp_lt_exp.mpr h1)
      have hrLeDyad : r ≤ R_pad / (2 : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
        have := (le_div_iff₀ hr).mp h2kLe; linarith only [this]
      have hθkEq : θ ^ k = ((2 : ℝ) ^ k) ^ (-β) := by
        rw [← hTwoPowβ, ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) k, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hInv2kLe : ((2 : ℝ) ^ k)⁻¹ ≤ 2 * (r / R_pad) := by
        rw [inv_le_iff_one_le_mul₀' (by positivity)]
        have h1 : R_pad < r * ((2 : ℝ) ^ k * 2) := by
          have := (div_lt_iff₀ hr).mp h2k1Gt; rw [pow_succ] at this; linarith only [this]
        rw [mul_div_assoc', mul_div_assoc', one_le_div hRpad]; linarith only [h1]
      have hPow2k : ((2 : ℝ) ^ k) ^ (-β) ≤ (2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        have h1 : (((2 : ℝ) ^ k)⁻¹) ^ β ≤ (2 * (r / R_pad)) ^ β :=
          Real.rpow_le_rpow (by positivity) hInv2kLe hβPos.le
        rw [Real.mul_rpow two_pos.le (div_nonneg hr.le hRpad.le), Real.div_rpow hr.le hRpad.le,
          div_eq_mul_inv, ← Real.rpow_neg hRpad.le] at h1
        linarith only [h1, show (2 : ℝ) ^ β * (r ^ β * R_pad ^ (-β)) = (2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β by ring]
      calc E r ≤ E (R_pad / (2 : ℝ) ^ k) := hEMono hrLeDyad (div_le_self hRpad.le (one_le_pow₀ one_le_two))
        _ ≤ θ ^ k * E R_pad := hDyadic k
        _ ≤ θ ^ k * E_tot := mul_le_mul_of_nonneg_left (hEnergy p hp) (pow_nonneg hθPos.le k)
        _ ≤ ((2 : ℝ) ^ β * R_pad ^ (-β) * r ^ β) * E_tot := by rw [hθkEq]; exact mul_le_mul_of_nonneg_right hPow2k hE
        _ = (2 : ℝ) ^ β * R_pad ^ (-β) * E_tot * r ^ β := by ring
    -- Weak rectangular Poincaré on `Metric.ball p r = Ioo (p.1 - r) (p.1 + r) ×ˢ Ioo (p.2 - r) (p.2 + r)` via mollification!
    have hRectPoin : (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2) ≤ 8 * r ^ 2 * E r := by
      -- Obtain a small padding `δ > 0` around `closedBall p r` inside `Ω` (from `closedBall p R_pad ⊆ Ω` or open `Ω`):
      -- Reuse `rect_poincare_2d` on mollifications `w_k` on a slightly larger ball inside `Ω`!
      -- First get `δ > 0` with `closedBall p (r + 2 * δ) ⊆ Ω` (exact same radial clamp or simply since `closedBall p r ⊆ Ω` is compact!):
      obtain ⟨δ, hδPos, hPad⟩ : ∃ δ > 0, Metric.closedBall p (r + 2 * δ) ⊆ Ω := by
        have hCov : ∀ x ∈ Metric.closedBall p r, ∃ s > 0, Metric.closedBall x (2 * s) ⊆ Ω := fun x hx => by
          obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hΩ x (hPadSub p hp (Metric.closedBall_subset_closedBall hrLe hx))
          exact ⟨s / 4, by positivity, (Metric.closedBall_subset_ball (by linarith only [hs])).trans hsub⟩
        choose s_x hsxPos hsxSub using hCov
        obtain ⟨S, hS⟩ := (isCompact_closedBall p r).elim_finite_subcover
          (fun x : Metric.closedBall p r => Metric.ball x.1 (s_x x.1 x.2))
          (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hsxPos x hx)⟩)
        have hSne : S.Nonempty := by
          obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hS (Metric.mem_closedBall_self hr.le)); exact ⟨q, hqS⟩
        obtain ⟨q₀, hq₀S, hq₀Min⟩ := S.exists_min_image (fun q => s_x q.1 q.2) hSne
        refine ⟨s_x q₀.1 q₀.2 / 2, half_pos (hsxPos q₀.1 q₀.2), fun x hx => ?_⟩
        let y : ℝ × ℝ := (max (p.1 - r) (min x.1 (p.1 + r)), max (p.2 - r) (min x.2 (p.2 + r)))
        have hyMem : y ∈ Metric.closedBall p r := by
          rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
          dsimp only [y]
          exact ⟨⟨by linarith only [le_max_left (p.1 - r) (min x.1 (p.1 + r))],
                  by linarith only [max_le (show p.1 - r ≤ p.1 + r by linarith only [hr]) (min_le_right x.1 (p.1 + r))]⟩,
                 ⟨by linarith only [le_max_left (p.2 - r) (min x.2 (p.2 + r))],
                  by linarith only [max_le (show p.2 - r ≤ p.2 + r by linarith only [hr]) (min_le_right x.2 (p.2 + r))]⟩⟩
        have hDistXY : dist x y ≤ s_x q₀.1 q₀.2 := by
          rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hx
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
          have hClamp (a b c d : ℝ) (hcd : 0 ≤ d) (hlo : c - b - d ≤ a) (hhi : a ≤ c + b + d) (hb : 0 ≤ b) :
              -d ≤ a - max (c - b) (min a (c + b)) ∧ a - max (c - b) (min a (c + b)) ≤ d := by
            rcases le_total a (c - b) with h1 | h1
            · rw [min_eq_left (by linarith only [h1, hb]), max_eq_left h1]; exact ⟨by linarith only [hlo], by linarith only [h1, hcd]⟩
            · rcases le_total a (c + b) with h2 | h2
              · rw [min_eq_left h2, max_eq_right h1]; exact ⟨by linarith only [hcd], by linarith only [hcd]⟩
              · rw [min_eq_right h2, max_eq_right (by linarith only [hb])]; exact ⟨by linarith only [h2, hcd], by linarith only [hhi]⟩
          dsimp only [y]
          exact ⟨hClamp x.1 r p.1 (s_x q₀.1 q₀.2) (hsxPos q₀.1 q₀.2).le (by linarith only [hx.1.1]) (by linarith only [hx.1.2]) hr.le,
                 hClamp x.2 r p.2 (s_x q₀.1 q₀.2) (hsxPos q₀.1 q₀.2).le (by linarith only [hx.2.1]) (by linarith only [hx.2.2]) hr.le⟩
        obtain ⟨q, hqS, hyq⟩ := Set.mem_iUnion₂.mp (hS hyMem)
        refine hsxSub q.1 q.2 ?_
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hyq
        calc dist x q.1 ≤ dist x y + dist y q.1 := dist_triangle _ _ _
          _ ≤ s_x q₀.1 q₀.2 + s_x q.1 q.2 := add_le_add hDistXY hyq.le
          _ ≤ 2 * s_x q.1 q.2 := by linarith only [hq₀Min q hqS]
      let B_pad := Metric.ball p (r + 2 * δ)
      have hwLpP : MemLp w 2 (volume.restrict B_pad) :=
        (hPDE.w_memLp _ (isCompact_closedBall p (r + 2 * δ)) hPad).mono_measure (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
      have hgtLpP : MemLp g_t 2 (volume.restrict B_pad) :=
        (hPDE.gt_memLp _ (isCompact_closedBall p (r + 2 * δ)) hPad).mono_measure (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
      have hgyLpP : MemLp g_y 2 (volume.restrict B_pad) :=
        (hPDE.gy_memLp _ (isCompact_closedBall p (r + 2 * δ)) hPad).mono_measure (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
      let w₀ := B_pad.indicator w
      let gt₀ := B_pad.indicator g_t
      let gy₀ := B_pad.indicator g_y
      have hgt₀Lp : MemLp gt₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgtLpP
      have hgy₀Lp : MemLp gy₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hgyLpP
      let φ_k (k : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
        ⟨δ / (4 * ((k + 2 : ℕ) : ℝ)), δ / (2 * ((k + 2 : ℕ) : ℝ)), by positivity,
          by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδPos, (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]⟩
      have hφkRad (k : ℕ) : (φ_k k).rOut < δ := by
        change δ / (2 * ((k + 2 : ℕ) : ℝ)) < δ
        have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        exact div_lt_self hδPos (by linarith only [h2])
      have hφkTend0 : Tendsto (fun k => (φ_k k).rOut) atTop (𝓝 0) := by
        change Tendsto (fun k : ℕ => δ / (2 * ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0)
        have hEq : (fun k : ℕ => δ / (2 * ((k + 2 : ℕ) : ℝ))) = fun k : ℕ => (δ / 2) / ((k + 2 : ℕ) : ℝ) := funext fun k => by ring
        rw [hEq]; exact (tendsto_const_div_atTop_nhds_zero_nat (δ / 2)).comp (tendsto_add_atTop_nat 2)
      have hBallEqRect : Metric.ball p r = Ioo (p.1 - r) (p.1 + r) ×ˢ Ioo (p.2 - r) (p.2 + r) := by
        ext ⟨x, y⟩
        simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, Set.mem_prod, Set.mem_Ioo]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hRectK (k : ℕ) :
          (∫ q in Metric.ball p r, (prodMollify (φ_k k) w₀ q - sqBallAvg (prodMollify (φ_k k) w₀) p r) ^ 2) ≤
            8 * r ^ 2 * (∫ q in Metric.ball p r, ((prodMollify (φ_k k) gt₀ q) ^ 2 + (prodMollify (φ_k k) gy₀ q) ^ 2)) := by
        obtain ⟨hwkCD, hwkFD⟩ := weak_mollify_fderiv hδPos (by linarith only [hr, hδPos]) hPad
          hwLpP hgtLpP hgyLpP hPDE.weak_dt hPDE.weak_dy (φ_k k) (hφkRad k)
        have hRP := rect_poincare_2d isOpen_univ (show p.1 - r < p.1 + r by linarith only [hr])
          (show p.2 - r < p.2 + r by linarith only [hr]) (Set.subset_univ _)
          (hwkCD.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
        dsimp only at hRP
        rw [← hBallEqRect, volume_real_sqBall p hr] at hRP
        have hSide : max (((p.1 + r) - (p.1 - r)) ^ 2) (((p.2 + r) - (p.2 - r)) ^ 2) * 2 = 8 * r ^ 2 := by
          rw [show (p.1 + r) - (p.1 - r) = 2 * r by ring, show (p.2 + r) - (p.2 - r) = 2 * r by ring, max_self]; ring
        rw [hSide] at hRP
        refine hRP.trans_eq ?_
        congr 1
        refine setIntegral_congr_fun measurableSet_ball fun q hq => ?_
        rw [(hwkFD q (Metric.ball_subset_ball (by linarith only [hδPos]) hq)).fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
        rfl
      -- Pass `k → ∞` (uniform convergence on `closedBall p r` for LHS, `L²` convergence for RHS):
      have hLimL : Tendsto (fun k => ∫ q in Metric.ball p r,
            (prodMollify (φ_k k) w₀ q - sqBallAvg (prodMollify (φ_k k) w₀) p r) ^ 2)
          atTop (𝓝 (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2)) := by
        have hwUnif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ q ∈ Metric.closedBall p r,
            |prodMollify (φ_k k) w₀ q - w q| ≤ ε := by
          intro ε hε
          have hUC := (isCompact_closedBall p (r + 2 * δ)).uniformContinuousOn_of_continuous (hwCont.mono hPad)
          obtain ⟨η, hηPos, hη⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφkTend0) (min η δ) (lt_min hηPos hδPos)
          refine ⟨N, fun k hk q hq => ?_⟩
          have hOutLt : (φ_k k).rOut < min η δ := by
            have h1 := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (φ_k k).rOut_pos] at h1
          have hqB : q ∈ B_pad := Metric.closedBall_subset_ball (by linarith only [hδPos]) hq
          have hDist := (φ_k k).dist_normed_convolution_le (μ := volume) (g := w₀) (x₀ := q) (ε := ε)
            ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hwLpP).aestronglyMeasurable fun y hy => by
              have hyB : y ∈ B_pad := by
                rw [Metric.mem_ball] at hy ⊢; rw [Metric.mem_closedBall] at hq
                calc dist y p ≤ dist y q + dist q p := dist_triangle _ _ _
                  _ < (φ_k k).rOut + r := add_lt_add_of_lt_of_le hy hq
                  _ < r + 2 * δ := by linarith only [hOutLt.trans_le (min_le_right _ _), hδPos]
              dsimp only [w₀]; rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hqB]
              exact (hη y (Metric.ball_subset_closedBall hyB) q (Metric.ball_subset_closedBall hqB)
                ((Metric.mem_ball.mp hy).trans (hOutLt.trans_le (min_le_left _ _)))).le
          dsimp only [prodMollify, w₀] at hDist ⊢
          rwa [Set.indicator_of_mem hqB, Real.dist_eq] at hDist
        have hClosR : Metric.closedBall p r ⊆ Ω := (Metric.closedBall_subset_closedBall hrLe).trans (hPadSub p hp)
        have hIntW : IntegrableOn w (Metric.ball p r) :=
          ((hwCont.mono hClosR).integrableOn_compact (isCompact_closedBall p r)).mono_set Metric.ball_subset_closedBall
        have hIntDiffW : IntegrableOn (fun q => (w q - sqBallAvg w p r) ^ 2) (Metric.ball p r) :=
          ((((hwCont.mono hClosR).sub continuousOn_const).pow 2).integrableOn_compact
            (isCompact_closedBall p r)).mono_set Metric.ball_subset_closedBall
        obtain ⟨Mw, hMw⟩ := ((isCompact_closedBall p r).image_of_continuousOn (hwCont.mono hClosR).norm).bddAbove
        let M0 := max Mw 0 + 1
        have hM0Pos : 0 < M0 := by dsimp only [M0]; linarith only [le_max_right Mw 0]
        rw [Metric.tendsto_atTop]
        intro ε hε
        let VB := 4 * r ^ 2 + 1
        have hVBPos : 0 < VB := by dsimp only [VB]; positivity
        let η := min 1 (ε / (16 * (M0 + 1) * VB))
        have hηPos : 0 < η := lt_min zero_lt_one (by positivity)
        obtain ⟨N, hN⟩ := hwUnif η hηPos
        refine ⟨N, fun k hk => ?_⟩
        have hContWk : Continuous (prodMollify (φ_k k) w₀) :=
          (φ_k k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            (φ_k k).continuous_normed (((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hwLpP).locallyIntegrable one_le_two)
        have hIntWk : IntegrableOn (prodMollify (φ_k k) w₀) (Metric.ball p r) :=
          (hContWk.continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set Metric.ball_subset_closedBall
        have hIntDiffK : IntegrableOn (fun q => (prodMollify (φ_k k) w₀ q - sqBallAvg (prodMollify (φ_k k) w₀) p r) ^ 2) (Metric.ball p r) :=
          (((hContWk.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set Metric.ball_subset_closedBall
        have hAvgDiff : |sqBallAvg (prodMollify (φ_k k) w₀) p r - sqBallAvg w p r| ≤ η := by
          unfold sqBallAvg
          rw [← mul_sub, ← integral_sub hIntWk hIntW, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * r ^ 2)), ← Real.norm_eq_abs]
          have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on (hIntWk.sub hIntW).norm (g := fun _ => η) (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne)) measurableSet_ball
              fun q hq => by dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]; exact hN k hk q (Metric.ball_subset_closedBall hq))
          rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p hr] at h1
          calc (4 * r ^ 2)⁻¹ * ‖∫ q in Metric.ball p r, (prodMollify (φ_k k) w₀ q - w q)‖
              ≤ (4 * r ^ 2)⁻¹ * (4 * r ^ 2 * η) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = η := by field_simp [hr.ne']
        have hAvgBnd : |sqBallAvg w p r| ≤ M0 := by
          unfold sqBallAvg
          rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * r ^ 2)), ← Real.norm_eq_abs]
          have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on hIntW.norm (g := fun _ => M0) (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne)) measurableSet_ball
              fun q hq => (hMw ⟨q, Metric.ball_subset_closedBall hq, rfl⟩).trans (by dsimp only [M0]; linarith only [le_max_left Mw 0]))
          rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p hr] at h1
          calc (4 * r ^ 2)⁻¹ * ‖∫ q in Metric.ball p r, w q‖
              ≤ (4 * r ^ 2)⁻¹ * (4 * r ^ 2 * M0) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = M0 := by field_simp [hr.ne']
        rw [Real.dist_eq, ← integral_sub hIntDiffK hIntDiffW, ← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
        have hLe := setIntegral_mono_on (hIntDiffK.sub hIntDiffW).norm (g := fun _ => ε / (2 * VB)) (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne)) measurableSet_ball fun q hq => by
          have hqC : q ∈ Metric.closedBall p r := Metric.ball_subset_closedBall hq
          have hwq : |w q| ≤ M0 := (hMw ⟨q, hqC, rfl⟩).trans (by dsimp only [M0]; linarith only [le_max_left Mw 0])
          let a := prodMollify (φ_k k) w₀ q - sqBallAvg (prodMollify (φ_k k) w₀) p r
          let b := w q - sqBallAvg w p r
          have hDiff : |a - b| ≤ 2 * η := by
            have hEq : a - b = (prodMollify (φ_k k) w₀ q - w q) - (sqBallAvg (prodMollify (φ_k k) w₀) p r - sqBallAvg w p r) := by dsimp only [a, b]; ring
            rw [hEq]; exact (abs_sub _ _).trans (by linarith only [hN k hk q hqC, hAvgDiff])
          have hSum : |a + b| ≤ 4 * (M0 + 1) := by
            have hEq : a + b = ((prodMollify (φ_k k) w₀ q - w q) - (sqBallAvg (prodMollify (φ_k k) w₀) p r - sqBallAvg w p r)) +
                (2 * w q - 2 * sqBallAvg w p r) := by dsimp only [a, b]; ring
            rw [hEq]
            have hη1 : η ≤ 1 := min_le_left _ _
            have hB1 : |(prodMollify (φ_k k) w₀ q - w q) - (sqBallAvg (prodMollify (φ_k k) w₀) p r - sqBallAvg w p r)| ≤ 2 :=
              (abs_sub _ _).trans (by linarith only [hN k hk q hqC, hAvgDiff, hη1])
            have hB2 : |2 * w q - 2 * sqBallAvg w p r| ≤ 4 * M0 := by
              have := abs_sub (2 * w q) (2 * sqBallAvg w p r); rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos] at this; linarith only [this, hwq, hAvgBnd]
            exact (abs_add_le _ _).trans (by linarith only [hB1, hB2, hM0Pos])
          dsimp only [Pi.sub_apply]
          rw [Real.norm_eq_abs]
          change |a ^ 2 - b ^ 2| ≤ _
          rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
          calc |a - b| * |a + b| ≤ (2 * η) * (4 * (M0 + 1)) := mul_le_mul hDiff hSum (abs_nonneg _) (by positivity)
            _ = 8 * (M0 + 1) * η := by ring
            _ ≤ 8 * (M0 + 1) * (ε / (16 * (M0 + 1) * VB)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = ε / (2 * VB) := by field_simp [(by linarith only [hM0Pos] : M0 + 1 ≠ 0), hVBPos.ne']; ring
        rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p hr] at hLe
        have hLt : 4 * r ^ 2 * (ε / (2 * VB)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; dsimp only [VB]; nlinarith only [hε, sq_nonneg r]
        exact hLe.trans_lt hLt
      have hSqTend {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict B_pad)) :
          Tendsto (fun k => ∫ q in Metric.ball p r, (prodMollify (φ_k k) (B_pad.indicator f) q) ^ 2)
            atTop (𝓝 (∫ q in Metric.ball p r, (f q) ^ 2)) := by
        have hf₀Lp : MemLp (B_pad.indicator f) 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf
        have hLim0 := prodMollify_L2_tendsto hφkTend0 hf₀Lp
        have hSub : Metric.ball p r ⊆ B_pad := Metric.ball_subset_ball (by linarith only [hδPos])
        have hfR : MemLp f 2 (volume.restrict (Metric.ball p r)) := hf.mono_measure (Measure.restrict_mono hSub le_rfl)
        rw [Metric.tendsto_atTop]
        intro ε hε
        let D := 2 * Real.sqrt (∫ q in Metric.ball p r, (f q) ^ 2) + 2
        have hDPos : 0 < D := by dsimp only [D]; linarith only [Real.sqrt_nonneg (∫ q in Metric.ball p r, (f q) ^ 2)]
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hLim0) ((min 1 (ε / (2 * D))) ^ 2) (by positivity)
        refine ⟨N, fun k hk => ?_⟩
        have hMkR : MemLp (prodMollify (φ_k k) (B_pad.indicator f)) 2 (volume.restrict (Metric.ball p r)) :=
          (prodMollify_L2_contraction (φ_k k) hf₀Lp).1.restrict (Metric.ball p r)
        have hDiffLe : (∫ q in Metric.ball p r, (prodMollify (φ_k k) (B_pad.indicator f) q - f q) ^ 2) ≤
            ∫ q : ℝ × ℝ, (prodMollify (φ_k k) (B_pad.indicator f) q - B_pad.indicator f q) ^ 2 := by
          have hEqB : (∫ q in Metric.ball p r, (prodMollify (φ_k k) (B_pad.indicator f) q - f q) ^ 2) =
              ∫ q in Metric.ball p r, (prodMollify (φ_k k) (B_pad.indicator f) q - B_pad.indicator f q) ^ 2 :=
            setIntegral_congr_fun measurableSet_ball fun q hq => by rw [Set.indicator_of_mem (hSub hq)]
          rw [hEqB]
          exact setIntegral_le_integral (((prodMollify_L2_contraction (φ_k k) hf₀Lp).1.sub hf₀Lp).integrable_sq)
            (Eventually.of_forall fun _ => sq_nonneg _)
        have hSmall : (∫ q : ℝ × ℝ, (prodMollify (φ_k k) (B_pad.indicator f) q - B_pad.indicator f q) ^ 2) <
            (min 1 (ε / (2 * D))) ^ 2 := by
          have h1 := hN k hk
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
        have hNormDiff : ‖hMkR.toLp _ - hfR.toLp f‖ ≤ min 1 (ε / (2 * D)) := by
          have hEq : ‖hMkR.toLp _ - hfR.toLp f‖ = Real.sqrt (∫ q in Metric.ball p r, (prodMollify (φ_k k) (B_pad.indicator f) q - f q) ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
            congr 1; refine integral_congr_ae ?_
            filter_upwards [(hMkR.sub hfR).coeFn_toLp, Lp.coeFn_sub (hMkR.toLp _) (hfR.toLp f),
              hMkR.coeFn_toLp, hfR.coeFn_toLp] with q _ hSubQ h1 h2
            rw [RCLike.inner_apply, conj_trivial, hSubQ, Pi.sub_apply, h1, h2, sq]
          rw [hEq]
          have h1 := Real.sqrt_le_sqrt (hDiffLe.trans hSmall.le)
          rwa [Real.sqrt_sq (by positivity)] at h1
        have hEq1 : (∫ q in Metric.ball p r, (prodMollify (φ_k k) (B_pad.indicator f) q) ^ 2) = ‖hMkR.toLp _‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hMkR.coeFn_toLp] with q hq; rw [RCLike.inner_apply, conj_trivial, hq, sq]
        have hEq2 : (∫ q in Metric.ball p r, (f q) ^ 2) = ‖hfR.toLp f‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hfR.coeFn_toLp] with q hq; rw [RCLike.inner_apply, conj_trivial, hq, sq]
        rw [Real.dist_eq, hEq1, hEq2, show ‖hMkR.toLp _‖ ^ 2 - ‖hfR.toLp f‖ ^ 2 =
          (‖hMkR.toLp _‖ - ‖hfR.toLp f‖) * (‖hMkR.toLp _‖ + ‖hfR.toLp f‖) by ring, abs_mul]
        have hSubN : |‖hMkR.toLp _‖ - ‖hfR.toLp f‖| ≤ min 1 (ε / (2 * D)) := (abs_norm_sub_norm_le _ _).trans hNormDiff
        have hSumN : |‖hMkR.toLp _‖ + ‖hfR.toLp f‖| ≤ D := by
          rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          have h1 : ‖hMkR.toLp _‖ ≤ ‖hfR.toLp f‖ + 1 := by
            have := (abs_le.mp (hSubN.trans (min_le_left _ _))).2; linarith only [this]
          have h2 : ‖hfR.toLp f‖ = Real.sqrt (∫ q in Metric.ball p r, (f q) ^ 2) := by rw [hEq2, Real.sqrt_sq (norm_nonneg _)]
          dsimp only [D]; linarith only [h1, h2]
        calc |‖hMkR.toLp _‖ - ‖hfR.toLp f‖| * |‖hMkR.toLp _‖ + ‖hfR.toLp f‖|
            ≤ (ε / (2 * D)) * D := mul_le_mul (hSubN.trans (min_le_right _ _)) hSumN (abs_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp [hDPos.ne']
          _ < ε := half_lt_self hε
      have hLimR : Tendsto (fun k => 8 * r ^ 2 * (∫ q in Metric.ball p r, ((prodMollify (φ_k k) gt₀ q) ^ 2 + (prodMollify (φ_k k) gy₀ q) ^ 2)))
          atTop (𝓝 (8 * r ^ 2 * E r)) := by
        have hSub : Metric.ball p r ⊆ B_pad := Metric.ball_subset_ball (by linarith only [hδPos])
        have hSplitK (k : ℕ) : (∫ q in Metric.ball p r, ((prodMollify (φ_k k) gt₀ q) ^ 2 + (prodMollify (φ_k k) gy₀ q) ^ 2)) =
            (∫ q in Metric.ball p r, (prodMollify (φ_k k) gt₀ q) ^ 2) + (∫ q in Metric.ball p r, (prodMollify (φ_k k) gy₀ q) ^ 2) :=
          integral_add ((prodMollify_L2_contraction (φ_k k) hgt₀Lp).1.restrict _).integrable_sq
            ((prodMollify_L2_contraction (φ_k k) hgy₀Lp).1.restrict _).integrable_sq
        have hSplit0 : E r = (∫ q in Metric.ball p r, (g_t q) ^ 2) + (∫ q in Metric.ball p r, (g_y q) ^ 2) :=
          integral_add (hgtLpP.integrable_sq.mono_measure (Measure.restrict_mono hSub le_rfl))
            (hgyLpP.integrable_sq.mono_measure (Measure.restrict_mono hSub le_rfl))
        simp_rw [hSplitK]; rw [hSplit0]
        exact ((hSqTend hgtLpP).add (hSqTend hgyLpP)).const_mul (8 * r ^ 2)
      exact le_of_tendsto_of_tendsto hLimL hLimR (Eventually.of_forall hRectK)
    have hPowSplit : r ^ (2 + β) = r ^ 2 * r ^ β := by
      rw [Real.rpow_add hr, show r ^ (2 : ℝ) = r ^ 2 by exact_mod_cast Real.rpow_natCast r 2]
    calc (∫ q in Metric.ball p r, (w q - sqBallAvg w p r) ^ 2)
        ≤ 8 * r ^ 2 * E r := hRectPoin
      _ ≤ 8 * r ^ 2 * ((2 : ℝ) ^ β * R_pad ^ (-β) * E_tot * r ^ β) := mul_le_mul_of_nonneg_left hDecay (by positivity)
      _ = K * (r ^ 2 * r ^ β) := by dsimp only [K]; ring
      _ = K * r ^ (2 + β) := by rw [← hPowSplit]
  -- Apply `campanato_holder_embedding` and identify `w_rep = w` on `U` by continuity!
  have hwLp : ∀ p ∈ U, MemLp w 2 (volume.restrict (Metric.ball p R_pad)) := fun p hp =>
    (hPDE.w_memLp _ (isCompact_closedBall p R_pad) (hPadSub p hp)).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  obtain ⟨w_rep, hRepCont, hRepAvg, hRepHold, hRepAE⟩ := campanato_holder_embedding hU hRpad hβPos hKNN hwLp hCamp
  have hUsubΩ : U ⊆ Ω := fun p hp => hPadSub p hp (Metric.mem_closedBall_self hRpad.le)
  have hRepEq : ∀ p ∈ U, w p = w_rep p := fun p hp => by
    by_contra hNe
    have hDiffPos : 0 < |w p - w_rep p| := abs_pos.mpr (sub_ne_zero.mpr hNe)
    have hDiffCont : ContinuousOn (fun q => w q - w_rep q) U := (hwCont.mono hUsubΩ).sub hRepCont
    obtain ⟨δ₁, hδ₁Pos, hBallU⟩ := Metric.isOpen_iff.mp hU p hp
    obtain ⟨δ₂, hδ₂Pos, hClose⟩ := Metric.continuousWithinAt_iff.mp (hDiffCont p hp) (|w p - w_rep p| / 2) (half_pos hDiffPos)
    let δ : ℝ := min δ₁ δ₂
    have hδPos : 0 < δ := lt_min hδ₁Pos hδ₂Pos
    have hSubNull : Metric.ball p δ ⊆ {q | ¬w q = w_rep q} ∩ U := fun q hq => by
      have hqU : q ∈ U := hBallU (Metric.ball_subset_ball (min_le_left _ _) hq)
      have hqClose : |(w q - w_rep q) - (w p - w_rep p)| < |w p - w_rep p| / 2 := by
        simpa only [Real.dist_eq] using hClose hqU (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
      exact ⟨fun hEq => by rw [hEq, sub_self, zero_sub, abs_neg] at hqClose; linarith only [hqClose, hDiffPos], hqU⟩
    have hZero : volume (Metric.ball p δ) = 0 := by
      have hAE : ∀ᵐ q ∂volume.restrict U, w q = w_rep q := hRepAE
      rw [ae_iff, Measure.restrict_apply' hU.measurableSet] at hAE
      exact measure_mono_null hSubNull hAE
    have hVolReal0 : volume.real (Metric.ball p δ) = 0 := by rw [Measure.real, hZero, ENNReal.toReal_zero]
    rw [volume_real_sqBall p hδPos] at hVolReal0
    linarith only [hVolReal0, show (0 : ℝ) < 4 * δ ^ 2 by positivity]
  have hSqrtK : Real.sqrt K = Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) * R_pad ^ (-α) * Real.sqrt E_tot := by
    have hEq1 : K = (8 * (2 : ℝ) ^ (2 * α)) * (R_pad ^ (-α)) ^ 2 * E_tot := by
      dsimp only [K, β]
      rw [← Real.rpow_natCast (R_pad ^ (-α)) 2, ← Real.rpow_mul hRpad.le]
      have hExp : -(2 * α) = -α * ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [hExp]
    rw [hEq1, Real.sqrt_mul (mul_nonneg (by positivity) (sq_nonneg _)),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hRpad.le _)]
  have hβHalf : β / 2 = α := by dsimp only [β]; ring
  refine ⟨hαPos, hαLeHalf, hCNN, fun p hp => ?_, fun p hp q hq hDist => ?_⟩
  · -- Uniform `L^∞` bound from `hRepAvg` at `r = R_pad` + Cauchy–Schwarz on `|sqBallAvg w p R_pad|`:
    have h1 := hRepAvg p hp R_pad hRpad le_rfl
    rw [← hRepEq p hp, hβHalf, hSqrtK] at h1
    have hCancel : R_pad ^ (-α) * R_pad ^ α = 1 := by rw [← Real.rpow_add hRpad]; norm_num
    have h1' : |w p - sqBallAvg w p R_pad| ≤ C * Real.sqrt E_tot := by
      have hCoef : 2 / (1 - (2 : ℝ) ^ (-α)) ≤ 6 * (2 : ℝ) ^ α / (1 - (2 : ℝ) ^ (-α)) := by
        refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hqrLt1).le
        have h2a : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow one_le_two hαPos.le
        linarith only [h2a]
      have hEq1 : (2 / (1 - (2 : ℝ) ^ (-α))) * (Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) * R_pad ^ (-α) * Real.sqrt E_tot) * R_pad ^ α =
          (2 / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) * Real.sqrt E_tot := by
        calc _ = (2 / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) * Real.sqrt E_tot * (R_pad ^ (-α) * R_pad ^ α) := by ring
          _ = _ := by rw [hCancel, mul_one]
      rw [hEq1] at h1
      refine h1.trans ?_
      dsimp only [C, widmanConst]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hAvgBnd : |sqBallAvg w p R_pad| ≤ (2 * R_pad)⁻¹ * Real.sqrt E_w0 := by
      unfold sqBallAvg
      rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * R_pad ^ 2))]
      have hwLpP := hwLp p hp
      have hI1 : IntegrableOn w (Metric.ball p R_pad) := by
        haveI : IsFiniteMeasure (volume.restrict (Metric.ball p R_pad)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
        exact hwLpP.integrable one_le_two
      -- Cauchy–Schwarz: `(∫_B w)² ≤ (4 R_pad²) * ∫_B w²`:
      have hSqLe : (∫ q in Metric.ball p R_pad, w q) ^ 2 ≤ (4 * R_pad ^ 2) * E_w0 := by
        have hVar : 0 ≤ ∫ q in Metric.ball p R_pad, (w q - sqBallAvg w p R_pad) ^ 2 :=
          setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
        have hExp : (fun q => (w q - sqBallAvg w p R_pad) ^ 2) =
            fun q => ((w q) ^ 2 - (2 * sqBallAvg w p R_pad) * w q) + (sqBallAvg w p R_pad) ^ 2 := funext fun q => by ring
        have hSubI : IntegrableOn (fun q => (w q) ^ 2 - (2 * sqBallAvg w p R_pad) * w q) (Metric.ball p R_pad) :=
          hwLpP.integrable_sq.sub (hI1.const_mul _)
        rw [hExp, integral_add hSubI (integrableOn_const MeasureTheory.measure_ball_lt_top.ne),
          integral_sub hwLpP.integrable_sq (hI1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul,
          volume_real_sqBall p hRpad] at hVar
        have hMul : sqBallAvg w p R_pad * (4 * R_pad ^ 2) = ∫ q in Metric.ball p R_pad, w q := by
          unfold sqBallAvg; field_simp [hRpad.ne']
        have hLe1 : (sqBallAvg w p R_pad) ^ 2 * (4 * R_pad ^ 2) ≤ ∫ q in Metric.ball p R_pad, (w q) ^ 2 := by
          have : 2 * sqBallAvg w p R_pad * (∫ q in Metric.ball p R_pad, w q) = 2 * (sqBallAvg w p R_pad) ^ 2 * (4 * R_pad ^ 2) := by
            rw [← hMul]; ring
          linarith only [hVar, this]
        have hLe2 := hLe1.trans (hL2W p hp)
        have hMul2 := mul_le_mul_of_nonneg_left hLe2 (by positivity : 0 ≤ 4 * R_pad ^ 2)
        have hEqSq : (4 * R_pad ^ 2) * ((sqBallAvg w p R_pad) ^ 2 * (4 * R_pad ^ 2)) = (∫ q in Metric.ball p R_pad, w q) ^ 2 := by
          rw [← hMul]; ring
        linarith only [hMul2, hEqSq]
      have hAbsInt : |∫ q in Metric.ball p R_pad, w q| ≤ (2 * R_pad) * Real.sqrt E_w0 := by
        have hSq := Real.sqrt_le_sqrt hSqLe
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
          show 4 * R_pad ^ 2 = (2 * R_pad) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hSq
        exact hSq
      calc (4 * R_pad ^ 2)⁻¹ * |∫ q in Metric.ball p R_pad, w q|
          ≤ (4 * R_pad ^ 2)⁻¹ * ((2 * R_pad) * Real.sqrt E_w0) := mul_le_mul_of_nonneg_left hAbsInt (by positivity)
        _ = (2 * R_pad)⁻¹ * Real.sqrt E_w0 := by field_simp [hRpad.ne']; ring
    have hTri : |w p| ≤ |w p - sqBallAvg w p R_pad| + |sqBallAvg w p R_pad| :=
      calc |w p| = |(w p - sqBallAvg w p R_pad) + sqBallAvg w p R_pad| := by ring_nf
        _ ≤ |w p - sqBallAvg w p R_pad| + |sqBallAvg w p R_pad| := abs_add_le _ _
    linarith only [hTri, h1', hAvgBnd]
  · rw [hRepEq p hp, hRepEq q hq]
    have h1 := hRepHold p hp q hq hDist
    rw [hβHalf] at h1
    refine h1.trans_eq ?_
    dsimp only [C, widmanConst]
    change ((6 * (2 : ℝ) ^ α) / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt K * dist p q ^ α =
      ((6 * (2 : ℝ) ^ α) / (1 - (2 : ℝ) ^ (-α))) * Real.sqrt (8 * (2 : ℝ) ^ (2 * α)) * Real.sqrt E_tot *
        (dist p q / R_pad) ^ α
    rw [hSqrtK, Real.div_rpow dist_nonneg hRpad.le, div_eq_mul_inv (dist p q ^ α), ← Real.rpow_neg hRpad.le]; ring

/-! ### Part 3: Secant Lipschitzness and Main Weak-to-Classical Theorem -/

/-- Explicit Lipschitz constant for `inverseHeightSecant` on `[-c_hi, -c_lo]²`. -/
lemma inverseHeightSecant_lipschitz {c_lo c_hi p₁ q₁ p₂ q₂ : ℝ} (hclo : 0 < c_lo)
    (hp₁Lo : c_lo ≤ -p₁) (hp₁Hi : -p₁ ≤ c_hi) (hq₁Lo : c_lo ≤ -q₁) (hq₁Hi : -q₁ ≤ c_hi)
    (hp₂Lo : c_lo ≤ -p₂) (hp₂Hi : -p₂ ≤ c_hi) (hq₂Lo : c_lo ≤ -q₂) (hq₂Hi : -q₂ ≤ c_hi) :
    |inverseHeightSecant p₁ q₁ - inverseHeightSecant p₂ q₂| ≤
      (4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8) * (|p₁ - p₂| + |q₁ - q₂|) := by
  have hchiPos : 0 < c_hi := hclo.trans_le (hp₁Lo.trans hp₁Hi)
  have h1D (a b c d : ℝ) (ha : c_lo ≤ a) (haH : a ≤ c_hi) (hb : c_lo ≤ b) (hbH : b ≤ c_hi)
      (hc : c_lo ≤ c) (hcH : c ≤ c_hi) (hd : c_lo ≤ d) (hdH : d ≤ c_hi) :
      |((a * b ^ 3)⁻¹ + (a ^ 2 * b ^ 2)⁻¹ + (a ^ 3 * b)⁻¹) -
        ((c * d ^ 3)⁻¹ + (c ^ 2 * d ^ 2)⁻¹ + (c ^ 3 * d)⁻¹)| ≤
        (12 * c_hi ^ 3 / c_lo ^ 8) * (|a - c| + |b - d|) := by
    have haP : 0 < a := hclo.trans_le ha
    have hbP : 0 < b := hclo.trans_le hb
    have hcP : 0 < c := hclo.trans_le hc
    have hdP : 0 < d := hclo.trans_le hd
    -- Difference of monomials `(a^i b^j)⁻¹ - (c^i d^j)⁻¹` (`i + j = 4`):
    have hM (i j : ℕ) (hij : i + j = 4) (hi : 1 ≤ i) (hj : 1 ≤ j) :
        |(a ^ i * b ^ j)⁻¹ - (c ^ i * d ^ j)⁻¹| ≤ (4 * c_hi ^ 3 / c_lo ^ 8) * (|a - c| + |b - d|) := by
      have hNum : (a ^ i * b ^ j)⁻¹ - (c ^ i * d ^ j)⁻¹ =
          ((c ^ i - a ^ i) * d ^ j + a ^ i * (d ^ j - b ^ j)) / ((a ^ i * b ^ j) * (c ^ i * d ^ j)) := by
        field_simp [haP.ne', hbP.ne', hcP.ne', hdP.ne']; ring
      rw [hNum, abs_div, abs_of_pos (mul_pos (mul_pos (pow_pos haP i) (pow_pos hbP j)) (mul_pos (pow_pos hcP i) (pow_pos hdP j)))]
      have hDen : c_lo ^ 8 ≤ (a ^ i * b ^ j) * (c ^ i * d ^ j) := by
        have h1 : c_lo ^ 4 ≤ a ^ i * b ^ j := by
          rw [← hij, pow_add]
          exact mul_le_mul (pow_le_pow_left₀ hclo.le ha i) (pow_le_pow_left₀ hclo.le hb j) (by positivity) (by positivity)
        have h2 : c_lo ^ 4 ≤ c ^ i * d ^ j := by
          rw [← hij, pow_add]
          exact mul_le_mul (pow_le_pow_left₀ hclo.le hc i) (pow_le_pow_left₀ hclo.le hd j) (by positivity) (by positivity)
        calc c_lo ^ 8 = c_lo ^ 4 * c_lo ^ 4 := by ring
          _ ≤ (a ^ i * b ^ j) * (c ^ i * d ^ j) := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hPowDiff (x y : ℝ) (hx : 0 ≤ x) (hxH : x ≤ c_hi) (hy : 0 ≤ y) (hyH : y ≤ c_hi) (m : ℕ) :
          |x ^ m - y ^ m| ≤ (m : ℝ) * c_hi ^ (m - 1) * |x - y| := by
        induction m with
        | zero => simp
        | succ m ih =>
          cases m with
          | zero => simp
          | succ m =>
            have hId : x ^ (m + 2) - y ^ (m + 2) = x ^ (m + 1) * (x - y) + (x ^ (m + 1) - y ^ (m + 1)) * y := by ring
            rw [hId]
            have hT1 : |x ^ (m + 1) * (x - y)| ≤ c_hi ^ (m + 1) * |x - y| := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxH _) (abs_nonneg _)
            have hT2 : |(x ^ (m + 1) - y ^ (m + 1)) * y| ≤ ((m + 1 : ℕ) : ℝ) * c_hi ^ (m + 1) * |x - y| := by
              rw [abs_mul, abs_of_nonneg hy]
              calc |x ^ (m + 1) - y ^ (m + 1)| * y ≤ (((m + 1 : ℕ) : ℝ) * c_hi ^ m * |x - y|) * c_hi :=
                    mul_le_mul ih hyH hy (by positivity)
                _ = ((m + 1 : ℕ) : ℝ) * c_hi ^ (m + 1) * |x - y| := by rw [pow_succ]; ring
            refine (abs_add_le _ _).trans ?_
            have hCast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            simp only [Nat.add_sub_cancel] at hCast ⊢
            rw [hCast]
            linarith only [hT1, hT2, show (((m + 1 : ℕ) : ℝ) + 1) * c_hi ^ (m + 1) * |x - y| =
              c_hi ^ (m + 1) * |x - y| + ((m + 1 : ℕ) : ℝ) * c_hi ^ (m + 1) * |x - y| by ring]
      have hNumBnd : |(c ^ i - a ^ i) * d ^ j + a ^ i * (d ^ j - b ^ j)| ≤ 4 * c_hi ^ 3 * (|a - c| + |b - d|) := by
        have hiLe : (i : ℝ) ≤ 4 := by exact_mod_cast (by omega : i ≤ 4)
        have hjLe : (j : ℝ) ≤ 4 := by exact_mod_cast (by omega : j ≤ 4)
        have hT1 : |(c ^ i - a ^ i) * d ^ j| ≤ 4 * c_hi ^ 3 * |a - c| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hdP.le _), abs_sub_comm a c]
          have hP1 := hPowDiff c a hcP.le hcH haP.le haH i
          have hP2 : d ^ j ≤ c_hi ^ j := pow_le_pow_left₀ hdP.le hdH j
          have hExp : c_hi ^ (i - 1) * c_hi ^ j = c_hi ^ 3 := by rw [← pow_add]; congr 1; omega
          calc |c ^ i - a ^ i| * d ^ j ≤ ((i : ℝ) * c_hi ^ (i - 1) * |c - a|) * c_hi ^ j :=
                mul_le_mul hP1 hP2 (by positivity) (by positivity)
            _ = (i : ℝ) * (c_hi ^ (i - 1) * c_hi ^ j) * |c - a| := by ring
            _ = (i : ℝ) * c_hi ^ 3 * |c - a| := by rw [hExp]
            _ ≤ 4 * c_hi ^ 3 * |c - a| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hiLe (by positivity)) (abs_nonneg _)
        have hT2 : |a ^ i * (d ^ j - b ^ j)| ≤ 4 * c_hi ^ 3 * |b - d| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg haP.le _), abs_sub_comm b d]
          have hP1 := hPowDiff d b hdP.le hdH hbP.le hbH j
          have hP2 : a ^ i ≤ c_hi ^ i := pow_le_pow_left₀ haP.le haH i
          have hExp : c_hi ^ i * c_hi ^ (j - 1) = c_hi ^ 3 := by rw [← pow_add]; congr 1; omega
          calc a ^ i * |d ^ j - b ^ j| ≤ c_hi ^ i * ((j : ℝ) * c_hi ^ (j - 1) * |d - b|) :=
                mul_le_mul hP2 hP1 (abs_nonneg _) (by positivity)
            _ = (j : ℝ) * (c_hi ^ i * c_hi ^ (j - 1)) * |d - b| := by ring
            _ = (j : ℝ) * c_hi ^ 3 * |d - b| := by rw [hExp]
            _ ≤ 4 * c_hi ^ 3 * |d - b| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjLe (by positivity)) (abs_nonneg _)
        exact (abs_add_le _ _).trans (by linarith only [hT1, hT2])
      calc |(c ^ i - a ^ i) * d ^ j + a ^ i * (d ^ j - b ^ j)| / ((a ^ i * b ^ j) * (c ^ i * d ^ j))
          ≤ (4 * c_hi ^ 3 * (|a - c| + |b - d|)) / c_lo ^ 8 :=
            div_le_div₀ (by positivity) hNumBnd (by positivity) hDen
        _ = (4 * c_hi ^ 3 / c_lo ^ 8) * (|a - c| + |b - d|) := by ring
    have hM1 := hM 1 3 rfl le_rfl (by omega)
    have hM2 := hM 2 2 rfl (by omega) (by omega)
    have hM3 := hM 3 1 rfl (by omega) le_rfl
    simp only [pow_one] at hM1 hM3
    have hSplit : ((a * b ^ 3)⁻¹ + (a ^ 2 * b ^ 2)⁻¹ + (a ^ 3 * b)⁻¹) -
        ((c * d ^ 3)⁻¹ + (c ^ 2 * d ^ 2)⁻¹ + (c ^ 3 * d)⁻¹) =
        (((a * b ^ 3)⁻¹ - (c * d ^ 3)⁻¹) + ((a ^ 2 * b ^ 2)⁻¹ - (c ^ 2 * d ^ 2)⁻¹)) +
        ((a ^ 3 * b)⁻¹ - (c ^ 3 * d)⁻¹) := by ring
    rw [hSplit]
    have hT := (abs_add_le (((a * b ^ 3)⁻¹ - (c * d ^ 3)⁻¹) + ((a ^ 2 * b ^ 2)⁻¹ - (c ^ 2 * d ^ 2)⁻¹))
      ((a ^ 3 * b)⁻¹ - (c ^ 3 * d)⁻¹)).trans (add_le_add_left (abs_add_le _ _) _)
    have hAlg : 4 * c_hi ^ 3 / c_lo ^ 8 * (|a - c| + |b - d|) + 4 * c_hi ^ 3 / c_lo ^ 8 * (|a - c| + |b - d|) +
        4 * c_hi ^ 3 / c_lo ^ 8 * (|a - c| + |b - d|) = 12 * c_hi ^ 3 / c_lo ^ 8 * (|a - c| + |b - d|) := by ring
    linarith only [hT, hM1, hM2, hM3, hAlg]
  have hForm (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
      inverseHeightSecant p q = (Real.pi ^ 2 / 3) * (((-p) * (-q) ^ 3)⁻¹ + ((-p) ^ 2 * (-q) ^ 2)⁻¹ + ((-p) ^ 3 * (-q))⁻¹) := by
    unfold inverseHeightSecant; field_simp [hp, hq]
  rw [hForm p₁ q₁ (by linarith only [hclo, hp₁Lo]) (by linarith only [hclo, hq₁Lo]),
    hForm p₂ q₂ (by linarith only [hclo, hp₂Lo]) (by linarith only [hclo, hq₂Lo]),
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3)]
  have hMain := h1D (-p₁) (-q₁) (-p₂) (-q₂) hp₁Lo hp₁Hi hq₁Lo hq₁Hi hp₂Lo hp₂Hi hq₂Lo hq₂Hi
  rw [show -p₁ - -p₂ = -(p₁ - p₂) by ring, show -q₁ - -q₂ = -(q₁ - q₂) by ring, abs_neg, abs_neg] at hMain
  exact (mul_le_mul_of_nonneg_left hMain (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
/-- Helper 1 for `weakEL_to_classical_inverseHeight`:
For `e ∈ {(1, 0), (0, 1)}` and `0 < h ≤ R / 4`, the difference quotient `w_h` solves
`IsWeakDivEllipticRHS (ball p₀ (6 * R)) a_h 0 0 w_h wt_h wy_h` with uniform `L²` bound `E₀`. -/
private lemma weakEL_diffQuot_pde {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    {p₀ : ℝ × ℝ} {R : ℝ} (hRPos : 0 < R) (hClos8 : Metric.closedBall p₀ (8 * R) ⊆ Ω)
    {G v g_y : ℝ × ℝ → ℝ}
    (hGCont : ContinuousOn G Ω)
    (hvLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp v 2 (volume.restrict K))
    (hgyLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g_y 2 (volume.restrict K))
    (hgyBnd : ∀ᵐ p ∂volume.restrict Ω, c_lo ≤ -g_y p ∧ -g_y p ≤ c_hi)
    (hWeakDt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, v p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (1, 0)))
    (hWeakDy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (0, 1)))
    (hWeakEL : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p : ℝ × ℝ, (v p * fderiv ℝ φ p (1, 0) + inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1))) = 0)
    (e : ℝ × ℝ) (he : e = (1, 0) ∨ e = (0, 1)) {h : ℝ} (hhPos : 0 < h) (hhLe : h ≤ R / 4) :
    let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
    let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
    let E₀ : ℝ := max (∫ p in Metric.ball p₀ (8 * R), (v p) ^ 2) (∫ p in Metric.ball p₀ (8 * R), (g_y p) ^ 2)
    let w_h (p : ℝ × ℝ) : ℝ := (G (p + h • e) - G p) / h
    let wt_h (p : ℝ × ℝ) : ℝ := (v (p + h • e) - v p) / h
    let wy_h (p : ℝ × ℝ) : ℝ := (g_y (p + h • e) - g_y p) / h
    let a_h (p : ℝ × ℝ) : ℝ := inverseHeightSecant (g_y (p + h • e)) (g_y p)
    ContinuousOn w_h (Metric.ball p₀ (6 * R)) ∧
    AEStronglyMeasurable a_h (volume.restrict (Metric.ball p₀ (6 * R))) ∧
    (∀ᵐ p ∂volume.restrict (Metric.ball p₀ (6 * R)), lam ≤ a_h p ∧ a_h p ≤ Lam) ∧
    IsWeakDivEllipticRHS (Metric.ball p₀ (6 * R)) a_h (fun _ => 0) (fun _ => 0) w_h wt_h wy_h ∧
    (∫ p in Metric.ball p₀ (6 * R), (w_h p) ^ 2) ≤ E₀ := by
  intro lam Lam E₀ w_h wt_h wy_h a_h
  have heNorm : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp [Prod.norm_def]
  have hShiftSub {K : Set (ℝ × ℝ)} (hK : K ⊆ Metric.ball p₀ (6 * R)) :
      (fun p => p + h • e) '' K ⊆ Metric.closedBall p₀ (7 * R) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Metric.mem_closedBall]; have h1 := Metric.mem_ball.mp (hK hp)
    calc dist (p + h • e) p₀ ≤ dist (p + h • e) p + dist p p₀ := dist_triangle _ _ _
      _ ≤ h + 6 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hhPos.le, heNorm, mul_one]) h1.le
      _ ≤ 7 * R := by linarith only [hhLe, hRPos]
  have hClos7 : Metric.closedBall p₀ (7 * R) ⊆ Ω := (Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8
  have hShiftMem (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (6 * R)) : p + h • e ∈ Ω :=
    hClos7 (hShiftSub Set.Subset.rfl ⟨p, hp, rfl⟩)
  have hB6SubΩ : Metric.ball p₀ (6 * R) ⊆ Ω := (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hRPos]))).trans hClos8
  have hwCont : ContinuousOn w_h (Metric.ball p₀ (6 * R)) :=
    ((hGCont.comp (continuousOn_id.add continuousOn_const) hShiftMem).sub (hGCont.mono hB6SubΩ)).div_const h
  have hgyM1 : AEStronglyMeasurable (fun p => g_y (p + h • e)) (volume.restrict (Metric.ball p₀ (6 * R))) := by
    have hLp7 := hgyLp _ (isCompact_closedBall p₀ (7 * R)) hClos7
    have hMp : MeasurePreserving (fun p : ℝ × ℝ => p + h • e) volume volume := measurePreserving_add_right volume (h • e)
    have hInd : AEStronglyMeasurable (fun p => (Metric.closedBall p₀ (7 * R)).indicator g_y (p + h • e)) volume :=
      ((memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr hLp7).aestronglyMeasurable.comp_measurePreserving hMp
    refine (hInd.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    exact Set.indicator_of_mem (hShiftSub Set.Subset.rfl ⟨p, hp, rfl⟩) g_y
  ·   have hgyM2 : AEStronglyMeasurable g_y (volume.restrict (Metric.ball p₀ (6 * R))) :=
        (hgyLp _ (isCompact_closedBall p₀ (7 * R)) hClos7).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hRPos]))) le_rfl)
      have haMeas : AEStronglyMeasurable a_h (volume.restrict (Metric.ball p₀ (6 * R))) := by
        have hF : Measurable (fun z : ℝ × ℝ => inverseHeightSecant z.1 z.2) := by
          unfold inverseHeightSecant; fun_prop
        exact (hF.comp_aemeasurable (hgyM1.prodMk hgyM2).aemeasurable).aestronglyMeasurable
      have hShiftAE : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ (6 * R)), c_lo ≤ -g_y (p + h • e) ∧ -g_y (p + h • e) ≤ c_hi := by
        rw [ae_restrict_iff' measurableSet_ball]
        have h1 : ∀ᵐ q ∂volume, q ∈ Ω → c_lo ≤ -g_y q ∧ -g_y q ≤ c_hi := (ae_restrict_iff' hΩ.measurableSet).mp hgyBnd
        have h2 := (measurePreserving_add_right volume (h • e)).quasiMeasurePreserving.ae h1
        filter_upwards [h2] with p hp hpB; exact hp (hShiftMem p hpB)
      have hBaseAE : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ (6 * R)), c_lo ≤ -g_y p ∧ -g_y p ≤ c_hi :=
        ae_restrict_of_ae_restrict_of_subset hB6SubΩ hgyBnd
      have haBnd : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ (6 * R)), lam ≤ a_h p ∧ a_h p ≤ Lam := by
        filter_upwards [hShiftAE, hBaseAE] with p hp1 hp2
        exact inverseHeightSecant_bounds hclo hp1.1 hp1.2 hp2.1 hp2.2
      have hMemShift {f : ℝ × ℝ → ℝ} (hf : ∀ K, IsCompact K → K ⊆ Ω → MemLp f 2 (volume.restrict K))
          {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKSub : K ⊆ Metric.ball p₀ (6 * R)) :
          MemLp (fun p => (f (p + h • e) - f p) / h) 2 (volume.restrict K) := by
        have h1 : MemLp (fun p => f (p + h • e)) 2 (volume.restrict K) := by
          have hLp7 := hf _ (isCompact_closedBall p₀ (7 * R)) hClos7
          have hInd := ((memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr hLp7).comp_measurePreserving
            (measurePreserving_add_right volume (h • e))
          refine (hInd.mono_measure Measure.restrict_le_self).ae_eq ?_
          filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
          exact Set.indicator_of_mem (hShiftSub hKSub ⟨p, hp, rfl⟩) f
        have h2 : MemLp f 2 (volume.restrict K) := hf K hK (hKSub.trans hB6SubΩ)
        exact ((h1.sub h2).const_mul h⁻¹).ae_eq (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; ring)
      have hGLpAll (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKSub : K ⊆ Ω) : MemLp G 2 (volume.restrict K) := by
        haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
        obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hGCont.mono hKSub).norm).bddAbove
        refine MemLp.of_bound ((hGCont.mono hKSub).aestronglyMeasurable hK.measurableSet) (max M 0) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with p hp; exact (hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)
      -- Translation identity for test functions `ψ ∈ C^∞_c(ball p₀ (6 * R))`:
      have hShiftTest {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hSupp : HasCompactSupport ψ)
          (hSub : tsupport ψ ⊆ Metric.ball p₀ (6 * R)) :
          let ψ_s : ℝ × ℝ → ℝ := fun p => (ψ (p - h • e) - ψ p) / h
          ContDiff ℝ (⊤ : ℕ∞) ψ_s ∧ HasCompactSupport ψ_s ∧ tsupport ψ_s ⊆ Ω ∧
          (∀ p v, fderiv ℝ ψ_s p v = (fderiv ℝ ψ (p - h • e) v - fderiv ℝ ψ p v) / h) := by
        intro ψ_s
        have hCD : ContDiff ℝ (⊤ : ℕ∞) ψ_s := ((hψ.comp (contDiff_id.sub contDiff_const)).sub hψ).div_const h
        have hSuppSub : tsupport ψ_s ⊆ Metric.closedBall p₀ (7 * R) := by
          refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
          by_contra hNot
          apply hp; dsimp only [ψ_s]
          have h1 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
            hNot (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hRPos]) (hSub h')))
          have h2 : ψ (p - h • e) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
            apply hNot; rw [Metric.mem_closedBall]; have hb := Metric.mem_ball.mp (hSub h')
            calc dist p p₀ ≤ dist p (p - h • e) + dist (p - h • e) p₀ := dist_triangle _ _ _
              _ ≤ h + 6 * R := add_le_add (by rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hhPos.le, heNorm, mul_one]) hb.le
              _ ≤ 7 * R := by linarith only [hhLe, hRPos]
          rw [h1, h2]; simp
        have hComp : HasCompactSupport ψ_s := (isCompact_closedBall p₀ (7 * R)).of_isClosed_subset (isClosed_tsupport _) hSuppSub
        have hFD (p v : ℝ × ℝ) : fderiv ℝ ψ_s p v = (fderiv ℝ ψ (p - h • e) v - fderiv ℝ ψ p v) / h := by
          have hd1 : HasFDerivAt (fun q => ψ (q - h • e)) (fderiv ℝ ψ (p - h • e)) p := by
            have hT : HasFDerivAt (fun q : ℝ × ℝ => q - h • e) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
              simpa only [sub_zero,Pi.sub_def,id_eq] using (hasFDerivAt_id (𝕜 := ℝ) p).sub (hasFDerivAt_const (h • e) p)
            simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using ((hψ.differentiable (by simp) (p - h • e)).hasFDerivAt).comp p hT
          have hd2 := (hψ.differentiable (by simp) p).hasFDerivAt
          have hd := (hd1.sub hd2).mul_const h⁻¹
          have hFD0 : fderiv ℝ ψ_s p = h⁻¹ • (fderiv ℝ ψ (p - h • e) - fderiv ℝ ψ p) := by
            have hEqs : ψ_s = fun y => ((fun q => ψ (q - h • e)) - ψ) y * h⁻¹ := funext fun q => div_eq_mul_inv _ _
            rw [hEqs]; exact hd.fderiv
          rw [hFD0]; simp [div_eq_mul_inv]; ring
        exact ⟨hCD, hComp, hSuppSub.trans hClos7, hFD⟩
      have hShiftIBP {f φ : ℝ × ℝ → ℝ} (hf : ∀ K, IsCompact K → K ⊆ Ω → MemLp f 2 (volume.restrict K))
          (hφC : Continuous φ) (hφSupp : tsupport φ ⊆ Metric.ball p₀ (6 * R)) :
          (∫ p : ℝ × ℝ, ((f (p + h • e) - f p) / h) * φ p) =
            ∫ p : ℝ × ℝ, f p * ((φ (p - h • e) - φ p) / h) := by
        have hKComp : IsCompact (Metric.closedBall p₀ (6 * R)) := isCompact_closedBall p₀ (6 * R)
        have hK7Comp : IsCompact (Metric.closedBall p₀ (7 * R)) := isCompact_closedBall p₀ (7 * R)
        haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall p₀ (6 * R))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
        have hIntOfSupp {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Metric.closedBall p₀ (6 * R)))) :
            Integrable (fun p => g p * φ p) volume := by
          obtain ⟨M, hM⟩ := (hKComp.image hφC.norm).bddAbove
          have hOn : IntegrableOn (fun p => g p * φ p) (Metric.closedBall p₀ (6 * R)) :=
            ((hg.integrable one_le_two).norm.const_mul (max M 0)).mono'
              (hg.aestronglyMeasurable.mul (hφC.aestronglyMeasurable.mono_measure Measure.restrict_le_self)) (by
                filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
                rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))
          refine ((integrable_indicator_iff measurableSet_closedBall).mpr hOn).congr (Eventually.of_forall fun p => ?_)
          by_cases hp : p ∈ Metric.closedBall p₀ (6 * R)
          · rw [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]; dsimp only
            rw [image_eq_zero_of_notMem_tsupport fun h' => hp (Metric.ball_subset_closedBall (hφSupp h')), mul_zero]
        have hLpShift : MemLp (fun p => f (p + h • e)) 2 (volume.restrict (Metric.closedBall p₀ (6 * R))) := by
          have hLp7 := hf _ hK7Comp hClos7
          have hInd := ((memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr hLp7).comp_measurePreserving
            (measurePreserving_add_right volume (h • e))
          refine (hInd.mono_measure Measure.restrict_le_self).ae_eq ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
          refine Set.indicator_of_mem (by
            change p + h • e ∈ Metric.closedBall p₀ (7 * R)
            rw [Metric.mem_closedBall] at hp ⊢
            calc dist (p + h • e) p₀ ≤ dist (p + h • e) p + dist p p₀ := dist_triangle _ _ _
              _ ≤ h + 6 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hhPos.le, heNorm, mul_one]) hp
              _ ≤ 7 * R := by linarith only [hhLe, hRPos]) f
        have hI1 : Integrable (fun p => f (p + h • e) * φ p) volume := hIntOfSupp hLpShift
        have hI2 : Integrable (fun p => f p * φ p) volume := hIntOfSupp (hf _ hKComp ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8))
        have hI1' : Integrable (fun p => f p * φ (p - h • e)) volume := by
          simpa only [sub_add_cancel] using hI1.comp_sub_right (h • e)
        have hEq1 : (fun p => ((f (p + h • e) - f p) / h) * φ p) = fun p => h⁻¹ * (f (p + h • e) * φ p - f p * φ p) := funext fun p => by ring
        have hEq2 : (fun p => f p * ((φ (p - h • e) - φ p) / h)) = fun p => h⁻¹ * (f p * φ (p - h • e) - f p * φ p) := funext fun p => by ring
        rw [hEq1, hEq2, integral_const_mul, integral_const_mul, integral_sub hI1 hI2, integral_sub hI1' hI2]
        congr 2
        simpa only [sub_add_cancel] using (MeasureTheory.integral_sub_right_eq_self (μ := volume)
          (fun p : ℝ × ℝ => f (p + h • e) * φ p) (h • e)).symm
      have hFluxLp : ∀ K, IsCompact K → K ⊆ Ω → MemLp (fun p => inverseHeightFlux (g_y p)) 2 (volume.restrict K) := fun K hK hKSub => by
        haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
        have hM : AEStronglyMeasurable (fun p => inverseHeightFlux (g_y p)) (volume.restrict K) := by
          have hFm : Measurable inverseHeightFlux := by unfold inverseHeightFlux; fun_prop
          exact (hFm.comp_aemeasurable (hgyLp K hK hKSub).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        refine MemLp.of_bound hM (Real.pi ^ 2 / (3 * c_lo ^ 3)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hKSub hgyBnd] with p hp
        unfold inverseHeightFlux
        rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 3), abs_inv, abs_pow, abs_of_neg (by linarith only [hclo, hp.1])]
        have hPow : c_lo ^ 3 ≤ (-g_y p) ^ 3 := pow_le_pow_left₀ hclo.le hp.1 3
        calc (Real.pi ^ 2 / 3) * ((-g_y p) ^ 3)⁻¹ ≤ (Real.pi ^ 2 / 3) * (c_lo ^ 3)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hPow) (by positivity)
          _ = Real.pi ^ 2 / (3 * c_lo ^ 3) := by ring
      have hSuppApply {ψ : ℝ × ℝ → ℝ} (v : ℝ × ℝ) : tsupport (fun p => fderiv ℝ ψ p v) ⊆ tsupport ψ :=
        (closure_mono fun p hp => fun h0 : fderiv ℝ ψ p = 0 => Function.mem_support.mp hp (by simp [h0])).trans (tsupport_fderiv_subset ℝ)
      have hPDE_wh : IsWeakDivEllipticRHS (Metric.ball p₀ (6 * R)) a_h (fun _ => 0) (fun _ => 0) w_h wt_h wy_h := by
        refine ⟨fun K hK hKSub => hMemShift hGLpAll hK hKSub,
          fun K hK hKSub => hMemShift hvLp hK hKSub,
          fun K hK hKSub => hMemShift hgyLp hK hKSub, ?_, ?_, ?_⟩
        · intro ψ hψ hSupp hSub
          obtain ⟨hCDs, hCs, hSubs, hFDs⟩ := hShiftTest hψ hSupp hSub
          rw [hShiftIBP hvLp hψ.continuous hSub, hWeakDt _ hCDs hCs hSubs,
            hShiftIBP hGLpAll ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) ((hSuppApply (1, 0)).trans hSub)]
          congr 1; exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [hFDs p (1, 0)])
        · intro ψ hψ hSupp hSub
          obtain ⟨hCDs, hCs, hSubs, hFDs⟩ := hShiftTest hψ hSupp hSub
          rw [hShiftIBP hgyLp hψ.continuous hSub, hWeakDy _ hCDs hCs hSubs,
            hShiftIBP hGLpAll ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) ((hSuppApply (0, 1)).trans hSub)]
          congr 1; exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [hFDs p (0, 1)])
        · intro ψ hψ hSupp hSub
          obtain ⟨hCDs, hCs, hSubs, hFDs⟩ := hShiftTest hψ hSupp hSub
          simp only [zero_mul, add_zero, integral_zero]
          have hFluxAE : (fun p => a_h p * wy_h p * fderiv ℝ ψ p (0, 1)) =ᵐ[volume]
              fun p => ((inverseHeightFlux (g_y (p + h • e)) - inverseHeightFlux (g_y p)) / h) * fderiv ℝ ψ p (0, 1) := by
            have h1 : ∀ᵐ p ∂volume, p ∈ Metric.ball p₀ (6 * R) → c_lo ≤ -g_y (p + h • e) ∧ -g_y (p + h • e) ≤ c_hi :=
              (ae_restrict_iff' measurableSet_ball).mp hShiftAE
            have h2 : ∀ᵐ p ∂volume, p ∈ Metric.ball p₀ (6 * R) → c_lo ≤ -g_y p ∧ -g_y p ≤ c_hi :=
              (ae_restrict_iff' measurableSet_ball).mp hBaseAE
            filter_upwards [h1, h2] with p hp1 hp2
            by_cases hpB : p ∈ Metric.ball p₀ (6 * R)
            · have hNe1 : g_y (p + h • e) ≠ 0 := by linarith only [hclo, (hp1 hpB).1]
              have hNe2 : g_y p ≠ 0 := by linarith only [hclo, (hp2 hpB).1]
              dsimp only [a_h, wy_h]
              rw [inverseHeightFlux_sub_eq_secant hNe1 hNe2]; ring
            · have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hpB (hSub (tsupport_fderiv_subset ℝ h'))
              simp [h0]
          have hI1 : Integrable (fun p => wt_h p * fderiv ℝ ψ p (1, 0)) volume := by
            have hKComp := hSupp.isCompact
            haveI : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
            have hC1 : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
            obtain ⟨M, hM⟩ := (hKComp.image hC1.norm).bddAbove
            have hOn : IntegrableOn (fun p => wt_h p * fderiv ℝ ψ p (1, 0)) (tsupport ψ) :=
              (((hMemShift hvLp hKComp hSub).integrable one_le_two).norm.const_mul (max M 0)).mono'
                ((hMemShift hvLp hKComp hSub).aestronglyMeasurable.mul (hC1.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
                (by filter_upwards [ae_restrict_mem hKComp.measurableSet] with p hp
                    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))
            refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
            by_cases hp : p ∈ tsupport ψ; · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]; dsimp only
              have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (tsupport_fderiv_subset ℝ h')
              simp [h0]
          have hI2 : Integrable (fun p => a_h p * wy_h p * fderiv ℝ ψ p (0, 1)) volume := by
            have hKComp := hSupp.isCompact
            haveI : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
            have hC2 : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
            obtain ⟨M, hM⟩ := (hKComp.image hC2.norm).bddAbove
            have hlamPos : 0 < lam := by
              have hchiPos : 0 < c_hi := hclo.trans_le hchi
              dsimp only [lam]; positivity
            have haK : MemLp a_h 2 (volume.restrict (tsupport ψ)) :=
              MemLp.of_bound (haMeas.mono_measure (Measure.restrict_mono hSub le_rfl)) Lam
                ((ae_restrict_of_ae_restrict_of_subset hSub haBnd).mono fun _ hp => by rw [Real.norm_eq_abs, abs_of_pos (hlamPos.trans_le hp.1)]; exact hp.2)
            have hOn : IntegrableOn (fun p => a_h p * wy_h p * fderiv ℝ ψ p (0, 1)) (tsupport ψ) :=
              (((haK.integrable_mul (hMemShift hgyLp hKComp hSub)).norm).const_mul (max M 0)).mono'
                (((haK.aestronglyMeasurable.mul (hMemShift hgyLp hKComp hSub).aestronglyMeasurable)).mul
                  (hC2.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
                (by filter_upwards [ae_restrict_mem hKComp.measurableSet] with p hp
                    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))
            refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
            by_cases hp : p ∈ tsupport ψ; · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]; dsimp only
              have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (tsupport_fderiv_subset ℝ h')
              simp [h0]
          rw [integral_add hI1 hI2, integral_congr_ae hFluxAE,
            hShiftIBP hvLp ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) ((hSuppApply (1, 0)).trans hSub),
            hShiftIBP hFluxLp ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) ((hSuppApply (0, 1)).trans hSub)]
          have hEL := hWeakEL _ hCDs hCs hSubs
          have hIntT1 : Integrable (fun p => v p * fderiv ℝ (fun q => (ψ (q - h • e) - ψ q) / h) p (1, 0)) volume := by
            have hKComp := hCs.isCompact
            haveI : IsFiniteMeasure (volume.restrict (tsupport (fun q => (ψ (q - h • e) - ψ q) / h))) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
            have hC1 : Continuous (fun p => fderiv ℝ (fun q => (ψ (q - h • e) - ψ q) / h) p (1, 0)) :=
              (hCDs.continuous_fderiv (by simp)).clm_apply continuous_const
            obtain ⟨M, hM⟩ := (hKComp.image hC1.norm).bddAbove
            have hOn : IntegrableOn (fun p => v p * fderiv ℝ (fun q => (ψ (q - h • e) - ψ q) / h) p (1, 0))
                (tsupport (fun q => (ψ (q - h • e) - ψ q) / h)) :=
              (((hvLp _ hKComp hSubs).integrable one_le_two).norm.const_mul (max M 0)).mono'
                ((hvLp _ hKComp hSubs).aestronglyMeasurable.mul (hC1.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
                (by filter_upwards [ae_restrict_mem hKComp.measurableSet] with p hp
                    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))
            refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
            by_cases hp : p ∈ tsupport (fun q => (ψ (q - h • e) - ψ q) / h); · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]; dsimp only
              have h0 : fderiv ℝ (fun q => (ψ (q - h • e) - ψ q) / h) p = 0 :=
                image_eq_zero_of_notMem_tsupport fun h' => hp (tsupport_fderiv_subset ℝ h')
              simp [h0]
          have hIntT2 : Integrable (fun p => inverseHeightFlux (g_y p) * fderiv ℝ (fun q => (ψ (q - h • e) - ψ q) / h) p (0, 1)) volume := by
            have hKComp := hCs.isCompact
            haveI : IsFiniteMeasure (volume.restrict (tsupport (fun q => (ψ (q - h • e) - ψ q) / h))) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact hKComp.measure_lt_top⟩
            have hC2 : Continuous (fun p => fderiv ℝ (fun q => (ψ (q - h • e) - ψ q) / h) p (0, 1)) :=
              (hCDs.continuous_fderiv (by simp)).clm_apply continuous_const
            obtain ⟨M, hM⟩ := (hKComp.image hC2.norm).bddAbove
            have hOn : IntegrableOn (fun p => inverseHeightFlux (g_y p) * fderiv ℝ (fun q => (ψ (q - h • e) - ψ q) / h) p (0, 1))
                (tsupport (fun q => (ψ (q - h • e) - ψ q) / h)) :=
              (((hFluxLp _ hKComp hSubs).integrable one_le_two).norm.const_mul (max M 0)).mono'
                ((hFluxLp _ hKComp hSubs).aestronglyMeasurable.mul (hC2.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
                (by filter_upwards [ae_restrict_mem hKComp.measurableSet] with p hp
                    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))
            refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
            by_cases hp : p ∈ tsupport (fun q => (ψ (q - h • e) - ψ q) / h); · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]; dsimp only
              have h0 : fderiv ℝ (fun q => (ψ (q - h • e) - ψ q) / h) p = 0 :=
                image_eq_zero_of_notMem_tsupport fun h' => hp (tsupport_fderiv_subset ℝ h')
              simp [h0]
          rw [integral_add hIntT1 hIntT2] at hEL
          refine (congrArg₂ (· + ·)
            (integral_congr_ae (Eventually.of_forall fun p => by rw [hFDs p (1, 0)]))
            (integral_congr_ae (Eventually.of_forall fun p => by rw [hFDs p (0, 1)]))).symm.trans hEL
      have hL2Bnd : (∫ p in Metric.ball p₀ (6 * R), (w_h p) ^ 2) ≤ E₀ := by
        have h1 := weak_diffQuotient_L2_bound (R := 2 * R) (by positivity) hhPos (by linarith only [hhLe, hRPos])
          (by simpa only [show 4 * (2 * R) = 8 * R by ring] using hClos8) hGCont
          ((hvLp _ (isCompact_closedBall p₀ (8 * R)) hClos8).mono_measure (Measure.restrict_mono (by rw [show 4 * (2 * R) = 8 * R by ring]; exact Metric.ball_subset_closedBall) le_rfl))
          ((hgyLp _ (isCompact_closedBall p₀ (8 * R)) hClos8).mono_measure (Measure.restrict_mono (by rw [show 4 * (2 * R) = 8 * R by ring]; exact Metric.ball_subset_closedBall) le_rfl))
          hWeakDt hWeakDy he
        dsimp only at h1
        rw [show 3 * (2 * R) = 6 * R by ring, show 4 * (2 * R) = 8 * R by ring] at h1
        refine h1.trans ?_
        dsimp only [E₀]; split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact ⟨hwCont, haMeas, haBnd, hPDE_wh, hL2Bnd⟩

set_option maxHeartbeats 600000 in
/-- Helper 2 for `weakEL_to_classical_inverseHeight` (Pass 1 — De Giorgi–Nash / Widman):
Extracts a uniform `C^{0, α}` weak partial derivative `F_e` on `ball p₀ (3.5 * R)`. -/
private lemma weakEL_pass1_dir {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    {p₀ : ℝ × ℝ} {R : ℝ} (hRPos : 0 < R) (hClos8 : Metric.closedBall p₀ (8 * R) ⊆ Ω)
    {G v g_y : ℝ × ℝ → ℝ}
    (hGCont : ContinuousOn G Ω)
    (hvLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp v 2 (volume.restrict K))
    (hgyLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g_y 2 (volume.restrict K))
    (hgyBnd : ∀ᵐ p ∂volume.restrict Ω, c_lo ≤ -g_y p ∧ -g_y p ≤ c_hi)
    (hWeakDt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, v p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (1, 0)))
    (hWeakDy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (0, 1)))
    (hWeakEL : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p : ℝ × ℝ, (v p * fderiv ℝ φ p (1, 0) + inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1))) = 0)
    (e : ℝ × ℝ) (he : e = (1, 0) ∨ e = (0, 1)) :
    let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
    let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
    let α := widmanExp lam Lam
    0 < α ∧ α ≤ 1 / 2 ∧
    ∃ (F_e : ℝ × ℝ → ℝ) (H_e : ℝ),
      0 ≤ H_e ∧
      ContinuousOn F_e (Metric.ball p₀ (3.5 * R)) ∧
      (∀ p ∈ Metric.ball p₀ (3.5 * R), |F_e p| ≤ H_e) ∧
      (∀ p ∈ Metric.ball p₀ (3.5 * R), ∀ q ∈ Metric.ball p₀ (3.5 * R),
        |F_e p - F_e q| ≤ H_e * dist p q ^ α) ∧
      (∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball p₀ (3.5 * R) →
        (∫ p : ℝ × ℝ, F_e p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p e)) := by
  intro lam Lam α
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  have hlamPos : 0 < lam := by dsimp only [lam]; positivity
  have hlamLe : lam ≤ Lam := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le hchi 4)
  let E₀ : ℝ := max (∫ p in Metric.ball p₀ (8 * R), (v p) ^ 2) (∫ p in Metric.ball p₀ (8 * R), (g_y p) ^ 2)
  have hE₀NN : 0 ≤ E₀ := le_trans (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _) (le_max_left _ _)
  let C_w := widmanConst lam Lam
  let E_grad : ℝ := (80 * max 1 Lam / min 1 lam) / R ^ 2 * E₀
  have hEgradNN : 0 ≤ E_grad := by
    have hMinP : 0 < min 1 lam := lt_min zero_lt_one hlamPos
    have hMaxP : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [E_grad]; positivity
  have hDiffQuotPDE (e' : ℝ × ℝ) (he' : e' = (1, 0) ∨ e' = (0, 1)) {h : ℝ} (hhP : 0 < h) (hhL : h ≤ R / 4) :=
    weakEL_diffQuot_pde hΩ hclo hchi hRPos hClos8 hGCont hvLp hgyLp hgyBnd hWeakDt hWeakDy hWeakEL e' he' hhP hhL
  let h_seq (n : ℕ) : ℝ := R / (4 * ((n + 2 : ℕ) : ℝ))
  have hhPos (n : ℕ) : 0 < h_seq n := by dsimp only [h_seq]; positivity
  have hhLe (n : ℕ) : h_seq n ≤ R / 4 := by
    dsimp only [h_seq]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    nlinarith only [hRPos, h1]
  have hhTend0 : Tendsto h_seq atTop (𝓝 0) := by
    have hEq : h_seq = fun n : ℕ => (R / 4) / ((n + 2 : ℕ) : ℝ) := funext fun n => by dsimp only [h_seq]; ring
    rw [hEq]; exact (tendsto_const_div_atTop_nhds_zero_nat (R / 4)).comp (tendsto_add_atTop_nat 2)
  let u_n (n : ℕ) (p : ℝ × ℝ) : ℝ := (G (p + h_seq n • e) - G p) / h_seq n
  have hWidmanN (n : ℕ) :
      0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C_w ∧
      (∀ p ∈ Metric.ball p₀ (3.5 * R), |u_n n p| ≤ C_w * Real.sqrt E_grad + (2 * R)⁻¹ * Real.sqrt E₀) ∧
      (∀ p ∈ Metric.ball p₀ (3.5 * R), ∀ q ∈ Metric.ball p₀ (3.5 * R), dist p q ≤ R / 2 →
        |u_n n p - u_n n q| ≤ C_w * Real.sqrt E_grad * (dist p q / R) ^ α) := by
    obtain ⟨hwC, haM, haB, hPDEw, hL2w⟩ := hDiffQuotPDE e he (hhPos n) (hhLe n)
    refine weak_widman_holder Metric.isOpen_ball Metric.isOpen_ball hlamPos hlamLe hRPos hEgradNN hE₀NN
      (fun p hp q hq => by
        rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
        calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
          _ < R + 3.5 * R := add_lt_add_of_le_of_lt hq hp
          _ < 6 * R := by linarith only [hRPos])
      haM haB hwC hPDEw (fun p hp => ?_) (fun p hp => ?_)
    · have hClos2 : Metric.closedBall p (2 * R) ⊆ Metric.ball p₀ (6 * R) := fun q hq => by
        rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
        calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
          _ < 2 * R + 3.5 * R := add_lt_add_of_le_of_lt hq hp
          _ < 6 * R := by linarith only [hRPos]
      have hCacc := weak_caccioppoli_ball Metric.isOpen_ball hRPos (by linarith only [hRPos] : R < 2 * R)
        hlamPos hlamLe hClos2 haM haB hwC hPDEw 0
      rw [show 2 * R - R = R by ring] at hCacc
      refine hCacc.trans (mul_le_mul_of_nonneg_left ?_ (by
        have h1 : 0 < min 1 lam := lt_min zero_lt_one hlamPos
        have h2 : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        positivity))
      have heNorm : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp [Prod.norm_def]
      have hClos6Shift : ∀ q ∈ Metric.closedBall p₀ (6 * R), q + h_seq n • e ∈ Ω := fun q hq =>
        hClos8 (by
          rw [Metric.mem_closedBall] at hq ⊢
          calc dist (q + h_seq n • e) p₀ ≤ dist (q + h_seq n • e) q + dist q p₀ := dist_triangle _ _ _
            _ ≤ h_seq n + 6 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos n).le, heNorm, mul_one]) hq
            _ ≤ 8 * R := by linarith only [hhLe n, hRPos])
      have hwC6 : ContinuousOn (fun q => ((G (q + h_seq n • e) - G q) / h_seq n) ^ 2) (Metric.closedBall p₀ (6 * R)) :=
        ((((hGCont.comp (continuousOn_id.add continuousOn_const) hClos6Shift).sub
          (hGCont.mono ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8))).div_const _).pow 2)
      have hIntW6 : IntegrableOn (fun q => ((G (q + h_seq n • e) - G q) / h_seq n) ^ 2) (Metric.ball p₀ (6 * R)) :=
        (hwC6.integrableOn_compact (isCompact_closedBall p₀ (6 * R))).mono_set Metric.ball_subset_closedBall
      have hSub : Metric.ball p (2 * R) \ Metric.ball p R ⊆ Metric.ball p₀ (6 * R) :=
        diff_subset.trans (Metric.ball_subset_closedBall.trans hClos2)
      have hEq0 : (∫ q in Metric.ball p (2 * R) \ Metric.ball p R, ((G (q + h_seq n • e) - G q) / h_seq n - 0) ^ 2) =
          ∫ q in Metric.ball p (2 * R) \ Metric.ball p R, ((G (q + h_seq n • e) - G q) / h_seq n) ^ 2 := by simp
      rw [hEq0]
      exact (setIntegral_mono_set hIntW6 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hSub)).trans hL2w
    · have hSub : Metric.ball p R ⊆ Metric.ball p₀ (6 * R) := fun q hq => by
        rw [Metric.mem_ball] at hp hq ⊢
        calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
          _ < R + 3.5 * R := add_lt_add hq hp
          _ < 6 * R := by linarith only [hRPos]
      have heNorm : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp [Prod.norm_def]
      have hClos6Shift : ∀ q ∈ Metric.closedBall p₀ (6 * R), q + h_seq n • e ∈ Ω := fun q hq =>
        hClos8 (by
          rw [Metric.mem_closedBall] at hq ⊢
          calc dist (q + h_seq n • e) p₀ ≤ dist (q + h_seq n • e) q + dist q p₀ := dist_triangle _ _ _
            _ ≤ h_seq n + 6 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos n).le, heNorm, mul_one]) hq
            _ ≤ 8 * R := by linarith only [hhLe n, hRPos])
      have hIntW6 : IntegrableOn (fun q => ((G (q + h_seq n • e) - G q) / h_seq n) ^ 2) (Metric.ball p₀ (6 * R)) :=
        ((((((hGCont.comp (continuousOn_id.add continuousOn_const) hClos6Shift).sub
          (hGCont.mono ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8))).div_const _).pow 2)).integrableOn_compact
          (isCompact_closedBall p₀ (6 * R))).mono_set Metric.ball_subset_closedBall
      exact (setIntegral_mono_set hIntW6 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hSub)).trans hL2w
  have hαPos : 0 < α := (hWidmanN 0).1
  have hαLe : α ≤ 1 / 2 := (hWidmanN 0).2.1
  refine ⟨hαPos, hαLe, ?_⟩
  ·   have hCwNN : 0 ≤ C_w := (hWidmanN 0).2.2.1
      let M_sup : ℝ := C_w * Real.sqrt E_grad + (2 * R)⁻¹ * Real.sqrt E₀
      have hMsupNN : 0 ≤ M_sup := add_nonneg (mul_nonneg hCwNN (Real.sqrt_nonneg _)) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      let H_loc : ℝ := C_w * Real.sqrt E_grad * R ^ (-α)
      have hHlocNN : 0 ≤ H_loc := mul_nonneg (mul_nonneg hCwNN (Real.sqrt_nonneg _)) (Real.rpow_nonneg hRPos.le _)
      let H_e : ℝ := max M_sup (max H_loc (2 * M_sup / (R / 2) ^ α))
      have hHeNN : 0 ≤ H_e := hMsupNN.trans (le_max_left _ _)
      have hUnifBd (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3.5 * R)) : |u_n n p| ≤ H_e :=
        ((hWidmanN n).2.2.2.1 p hp).trans (le_max_left _ _)
      have hUnifHold (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3.5 * R)) (q : ℝ × ℝ) (hq : q ∈ Metric.ball p₀ (3.5 * R)) :
          |u_n n p - u_n n q| ≤ H_e * dist p q ^ α := by
        have hGlob := holder_global_of_local_and_bound (half_pos hRPos) hαPos hHlocNN hMsupNN
          (hWidmanN n).2.2.2.1 (fun x hx y hy hD => by
            refine ((hWidmanN n).2.2.2.2 x hx y hy hD).trans_eq ?_
            rw [Real.div_rpow dist_nonneg hRPos.le, div_eq_mul_inv, ← Real.rpow_neg hRPos.le]; dsimp only [H_loc]; ring)
          p hp q hq
        exact hGlob.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
      obtain ⟨φ, F_e, hφMono, hFeBd, hFeHold, hFeUnif⟩ :=
        exists_subseq_unif_of_holder_ball (by positivity : 0 < 3.5 * R) hαPos hHeNN u_n hUnifBd hUnifHold
      have hFeCont : ContinuousOn F_e (Metric.ball p₀ (3.5 * R)) := fun p hp => Metric.continuousWithinAt_iff.mpr fun ε hε => by
        let δ : ℝ := (ε / (H_e + 1)) ^ (1 / α)
        refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε (by linarith only [hHeNN])) _, fun q hq hD => ?_⟩
        rw [Real.dist_eq]
        have h2 : dist q p ^ α ≤ ε / (H_e + 1) := by
          calc dist q p ^ α ≤ δ ^ α := Real.rpow_le_rpow dist_nonneg hD.le hαPos.le
            _ = ε / (H_e + 1) := by dsimp only [δ]; rw [← Real.rpow_mul (div_pos hε (by linarith only [hHeNN])).le, one_div_mul_cancel hαPos.ne', Real.rpow_one]
        have h3 : H_e * (ε / (H_e + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hHeNN])]; nlinarith only [hε]
        exact ((hFeHold q hq p hp).trans (mul_le_mul_of_nonneg_left h2 hHeNN)).trans_lt h3
      refine ⟨F_e, H_e, hHeNN, hFeCont, hFeBd, hFeHold, fun ψ hψ hSupp hSub => ?_⟩
      -- Pass `n → ∞` in `∫ u_n (φ n) * ψ = ∫ G * (ψ(· - h e) - ψ) / h → -∫ G * ∂_e ψ`!
      have heNorm : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp [Prod.norm_def]
      let K := tsupport ψ
      have hKComp : IsCompact K := hSupp.isCompact
      have hψC : Continuous ψ := hψ.continuous
      have hψeC : Continuous (fun p => fderiv ℝ ψ p e) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      obtain ⟨Mψ, hMψ⟩ := (hKComp.image hψC.norm).bddAbove
      have hLimL : Tendsto (fun n => ∫ p : ℝ × ℝ, u_n (φ n) p * ψ p) atTop (𝓝 (∫ p : ℝ × ℝ, F_e p * ψ p)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let Bψ := max Mψ 0 + 1
        have hBψPos : 0 < Bψ := by dsimp only [Bψ]; linarith only [le_max_right Mψ 0]
        obtain ⟨N, hN⟩ := hFeUnif (ε / (2 * Bψ * (volume.real K + 1))) (by positivity)
        refine ⟨N, fun n hn => ?_⟩
        have hOut {f : ℝ × ℝ → ℝ} : (∫ p : ℝ × ℝ, f p * ψ p) = ∫ p in K, f p * ψ p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun p hp => by
            rw [image_eq_zero_of_notMem_tsupport (f := ψ) hp, mul_zero]).symm
        rw [Real.dist_eq, hOut, hOut]
        have hShiftK : ∀ p ∈ K, p + h_seq (φ n) • e ∈ Ω := fun p hp =>
          hClos8 (by
            have hb := Metric.mem_ball.mp (hSub hp); rw [Metric.mem_closedBall]
            calc dist (p + h_seq (φ n) • e) p₀ ≤ dist (p + h_seq (φ n) • e) p + dist p p₀ := dist_triangle _ _ _
              _ ≤ h_seq (φ n) + 3.5 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos _).le, heNorm, mul_one]) hb.le
              _ ≤ 8 * R := by linarith only [hhLe (φ n), hRPos])
        have hKSubΩ : K ⊆ Ω := hSub.trans (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8))
        have hI1 : IntegrableOn (fun p => u_n (φ n) p * ψ p) K :=
          (((((hGCont.comp (continuousOn_id.add continuousOn_const) hShiftK).sub (hGCont.mono hKSubΩ)).div_const _).mul hψC.continuousOn).integrableOn_compact hKComp)
        have hI2 : IntegrableOn (fun p => F_e p * ψ p) K := ((hFeCont.mono hSub).mul hψC.continuousOn).integrableOn_compact hKComp
        rw [← integral_sub hI1 hI2, ← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
        have hLe := setIntegral_mono_on (hI1.sub hI2).norm (g := fun _ => ε / (2 * Bψ * (volume.real K + 1)) * Bψ) (integrableOn_const (hs := hKComp.measure_lt_top.ne)) hKComp.measurableSet fun p hp => by
          dsimp only [Pi.sub_apply]; rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          have h2 : |ψ p| ≤ Bψ := (hMψ ⟨p, hp, rfl⟩).trans (by dsimp only [Bψ]; linarith only [le_max_left Mψ 0])
          exact mul_le_mul (hN n hn p (hSub hp)) h2 (abs_nonneg _) (by positivity)
        rw [setIntegral_const, smul_eq_mul] at hLe
        have hVolK : 0 ≤ volume.real K := MeasureTheory.measureReal_nonneg
        have hLt : volume.real K * (ε / (2 * Bψ * (volume.real K + 1)) * Bψ) < ε := by
          have hS : volume.real K * (ε / (2 * Bψ * (volume.real K + 1)) * Bψ) = (ε / 2) * (volume.real K / (volume.real K + 1)) := by
            field_simp [hBψPos.ne', (by linarith only [hVolK] : volume.real K + 1 ≠ 0)]
          rw [hS]; nlinarith only [(div_le_one (by linarith only [hVolK])).mpr (by linarith : volume.real K ≤ volume.real K + 1), hε]
        exact hLe.trans_lt hLt
      have hLimR : Tendsto (fun n => ∫ p : ℝ × ℝ, u_n (φ n) p * ψ p) atTop (𝓝 (-(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p e))) := by
        -- Compare against `-(∫ G * ∂_e ψ)` via `hWeakDt` / `hWeakDy`:
        -- Even faster: `∫ u_n (φ n) * ψ = ∫ G * (ψ(· - h e) - ψ) / h` and `(ψ(p - h e) - ψ p) / h → -fderiv ψ p e` uniformly!
        have hψeCD2 : ContDiff ℝ (2 : ℕ∞) (fun q => fderiv ℝ ψ q e) :=
          (hψ.fderiv_right (m := (2 : ℕ∞)) (by exact_mod_cast (le_top : (3 : ℕ∞) ≤ ⊤))).clm_apply contDiff_const
        have hψ2Cont : Continuous (fun p => fderiv ℝ (fun q => fderiv ℝ ψ q e) p e) :=
          (hψeCD2.continuous_fderiv (by norm_num)).clm_apply continuous_const
        have hψ2Supp : HasCompactSupport (fun p => fderiv ℝ (fun q => fderiv ℝ ψ q e) p e) :=
          (((hSupp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ e).map_zero).fderiv ℝ).comp_left
            (ContinuousLinearMap.apply ℝ ℝ e).map_zero
        obtain ⟨M₂, hM₂⟩ := (hψ2Supp.isCompact.image hψ2Cont.norm).bddAbove
        let B₂ := max M₂ 0
        have hB₂NN : 0 ≤ B₂ := le_max_right M₂ 0
        have hψ2Bd (p : ℝ × ℝ) : |fderiv ℝ (fun q => fderiv ℝ ψ q e) p e| ≤ B₂ := by
          by_cases hp : p ∈ tsupport (fun q => fderiv ℝ (fun x => fderiv ℝ ψ x e) q e)
          · exact (hM₂ ⟨p, hp, rfl⟩).trans (le_max_left M₂ 0)
          · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact hB₂NN
        have hTaylor (h : ℝ) (hhNe : h ≠ 0) (p : ℝ × ℝ) :
            |(ψ (p - h • e) - ψ p) / h + fderiv ℝ ψ p e| ≤ B₂ * |h| := by
          have hFTC1 : (ψ (p - h • e) - ψ p) / h = -(∫ s in (0 : ℝ)..1, fderiv ℝ ψ (p - (s * h) • e) e) := by
            have hL : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
                HasDerivAt (fun t : ℝ => ψ (p - (t * h) • e)) (-(h * fderiv ℝ ψ (p - (s * h) • e) e)) s := fun s _ => by
              have hd1 := (hψ.differentiable (by simp) (p - (s * h) • e)).hasFDerivAt
              have hd2 : HasDerivAt (fun t : ℝ => p - (t * h) • e) (-(h • e)) s := by
                have h1 : HasDerivAt (fun t : ℝ => t * h) h s := by simpa only [one_mul,id_eq] using (hasDerivAt_id s).mul_const h
                simpa only [Pi.sub_def,zero_sub] using (hasDerivAt_const s p).sub (h1.smul_const e)
              have hC := hd1.comp_hasDerivAt s hd2
              rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul, smul_eq_mul] at hC; exact hC
            have hC1 : Continuous (fun s : ℝ => -(h * fderiv ℝ ψ (p - (s * h) • e) e)) :=
              (continuous_const.mul (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).neg
            have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hL (hC1.intervalIntegrable 0 1)
            simp only [one_mul, zero_mul, zero_smul, sub_zero] at h1
            rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
            exact (div_eq_iff hhNe).mpr (by linarith only [h1])
          have hSubI : IntervalIntegrable (fun s : ℝ => fderiv ℝ ψ (p - (s * h) • e) e) volume 0 1 :=
            (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const))).intervalIntegrable 0 1
          rw [hFTC1, show -(∫ s in (0 : ℝ)..1, fderiv ℝ ψ (p - (s * h) • e) e) + fderiv ℝ ψ p e =
              ∫ s in (0 : ℝ)..1, (fderiv ℝ ψ p e - fderiv ℝ ψ (p - (s * h) • e) e) by
            rw [intervalIntegral.integral_sub intervalIntegrable_const hSubI]; simp; ring]
          refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
          have hDiffBd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |fderiv ℝ ψ p e - fderiv ℝ ψ (p - (s * h) • e) e| ≤ B₂ * |h| := by
            have hL2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
                HasDerivAt (fun τ : ℝ => fderiv ℝ ψ (p - (τ * (s * h)) • e) e)
                  (-((s * h) * fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e)) t := fun t _ => by
              have hd1 := (hψeCD2.differentiable (by norm_num) (p - (t * (s * h)) • e)).hasFDerivAt
              have hd2 : HasDerivAt (fun τ : ℝ => p - (τ * (s * h)) • e) (-((s * h) • e)) t := by
                have h1 : HasDerivAt (fun τ : ℝ => τ * (s * h)) (s * h) t := by simpa only [one_mul,id_eq] using (hasDerivAt_id t).mul_const (s * h)
                simpa only [Pi.sub_def,zero_sub] using (hasDerivAt_const t p).sub (h1.smul_const e)
              have hC := hd1.comp_hasDerivAt t hd2
              rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul, smul_eq_mul] at hC; exact hC
            have hC2 : Continuous (fun t : ℝ => -((s * h) * fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e)) :=
              (continuous_const.mul (hψ2Cont.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).neg
            have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hL2 (hC2.intervalIntegrable 0 1)
            simp only [one_mul, zero_mul, zero_smul, sub_zero] at h2
            rw [abs_sub_comm, ← h2]
            refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
            have hLe := intervalIntegral.integral_mono_on zero_le_one (hC2.abs.intervalIntegrable 0 1)
              (intervalIntegrable_const (μ := volume) (c := B₂ * |h|)) fun t _ => by
              rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hs.1]
              calc s * |h| * |fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e|
                  ≤ 1 * |h| * B₂ := mul_le_mul (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h)) (hψ2Bd _) (abs_nonneg _) (by positivity)
                _ = B₂ * |h| := by ring
            simpa using hLe
          simpa using intervalIntegral.integral_mono_on zero_le_one
            ((continuous_const.sub (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).abs.intervalIntegrable 0 1)
            (intervalIntegrable_const (μ := volume) (c := B₂ * |h|)) hDiffBd
        let B4 := Metric.closedBall p₀ (4 * R)
        have hClos4 : B4 ⊆ Ω := (Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8
        obtain ⟨MG, hMG⟩ := ((isCompact_closedBall p₀ (4 * R)).image_of_continuousOn (hGCont.mono hClos4).norm).bddAbove
        let BG := max MG 0
        have hBGNN : 0 ≤ BG := le_max_right MG 0
        rw [Metric.tendsto_atTop]; intro ε hε
        have hTend0 : Tendsto (fun n => h_seq (φ n)) atTop (𝓝 0) := hhTend0.comp hφMono.tendsto_atTop
        let η := min (R / 4) (ε / (2 * (BG + 1) * (B₂ + 1) * (volume.real B4 + 1)))
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hTend0) η (lt_min (by positivity) (div_pos hε (by positivity)))
        refine ⟨N, fun n hn => ?_⟩
        have hhnLt : h_seq (φ n) < η := by simpa only [Real.dist_eq, sub_zero, abs_of_pos (hhPos _)] using hN n hn
        have hIBP : (∫ p : ℝ × ℝ, u_n (φ n) p * ψ p) = ∫ p : ℝ × ℝ, G p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n)) := by
          have hShiftK : ∀ p ∈ K, p + h_seq (φ n) • e ∈ Ω := fun p hp =>
            hClos8 (by
              have hb := Metric.mem_ball.mp (hSub hp); rw [Metric.mem_closedBall]
              calc dist (p + h_seq (φ n) • e) p₀ ≤ dist (p + h_seq (φ n) • e) p + dist p p₀ := dist_triangle _ _ _
                _ ≤ h_seq (φ n) + 3.5 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos _).le, heNorm, mul_one]) hb.le
                _ ≤ 8 * R := by linarith only [hhLe (φ n), hRPos])
          have hI1 : Integrable (fun p => G (p + h_seq (φ n) • e) * ψ p) volume := by
            have hOn : IntegrableOn (fun p => G (p + h_seq (φ n) • e) * ψ p) K :=
              ((hGCont.comp (continuousOn_id.add continuousOn_const) hShiftK).mul hψC.continuousOn).integrableOn_compact hKComp
            refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
            by_cases hp : p ∈ K; · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
          have hI2 : Integrable (fun p => G p * ψ p) volume := by
            have hOn : IntegrableOn (fun p => G p * ψ p) K :=
              ((hGCont.mono (hSub.trans (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8)))).mul hψC.continuousOn).integrableOn_compact hKComp
            refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
            by_cases hp : p ∈ K; · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
          have hI1' : Integrable (fun p => G p * ψ (p - h_seq (φ n) • e)) volume := by
            simpa only [sub_add_cancel] using hI1.comp_sub_right (h_seq (φ n) • e)
          have hEq1 : (fun p => u_n (φ n) p * ψ p) = fun p => (h_seq (φ n))⁻¹ * (G (p + h_seq (φ n) • e) * ψ p - G p * ψ p) :=
            funext fun p => by dsimp only [u_n]; ring
          have hEq2 : (fun p => G p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n))) =
              fun p => (h_seq (φ n))⁻¹ * (G p * ψ (p - h_seq (φ n) • e) - G p * ψ p) := funext fun p => by ring
          rw [hEq1, hEq2, integral_const_mul, integral_const_mul, integral_sub hI1 hI2, integral_sub hI1' hI2]
          congr 2; simpa only [sub_add_cancel] using (MeasureTheory.integral_sub_right_eq_self (μ := volume)
            (fun p : ℝ × ℝ => G (p + h_seq (φ n) • e) * ψ p) (h_seq (φ n) • e)).symm
        rw [Real.dist_eq, hIBP, sub_neg_eq_add]
        have hSupp1 : ∀ p ∉ B4, G p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n)) = 0 := fun p hp => by
          have h1 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
            hp (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hRPos]) (hSub h')))
          have h2 : ψ (p - h_seq (φ n) • e) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
            apply hp; rw [Metric.mem_closedBall]; have hb := Metric.mem_ball.mp (hSub h')
            calc dist p p₀ ≤ dist p (p - h_seq (φ n) • e) + dist (p - h_seq (φ n) • e) p₀ := dist_triangle _ _ _
              _ ≤ h_seq (φ n) + 3.5 * R := add_le_add (by rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (hhPos _).le, heNorm, mul_one]) hb.le
              _ ≤ 4 * R := by linarith only [hhLe (φ n), hRPos]
          rw [h1, h2]; simp
        have hSupp2 : ∀ p ∉ B4, G p * fderiv ℝ ψ p e = 0 := fun p hp => by
          have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
            hp (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hRPos]) (hSub (tsupport_fderiv_subset ℝ h'))))
          simp [h0]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp2]
        have hJ1 : IntegrableOn (fun p => G p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n))) B4 :=
          ((hGCont.mono hClos4).mul (((hψC.comp (continuous_id.sub continuous_const)).sub hψC).div_const _).continuousOn).integrableOn_compact
            (isCompact_closedBall p₀ (4 * R))
        have hJ2 : IntegrableOn (fun p => G p * fderiv ℝ ψ p e) B4 :=
          ((hGCont.mono hClos4).mul hψeC.continuousOn).integrableOn_compact (isCompact_closedBall p₀ (4 * R))
        rw [← integral_add hJ1 hJ2, ← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
        have hLe := setIntegral_mono_on (hJ1.add hJ2).norm (g := fun _ => BG * (B₂ * h_seq (φ n))) (integrableOn_const (hs := MeasureTheory.measure_closedBall_lt_top.ne))
          measurableSet_closedBall fun p hp => by
            dsimp only [Pi.add_apply]; rw [← mul_add, Real.norm_eq_abs, abs_mul]
            have hT := hTaylor (h_seq (φ n)) (hhPos _).ne' p
            rw [abs_of_pos (hhPos _)] at hT
            exact mul_le_mul ((hMG ⟨p, hp, rfl⟩).trans (le_max_left _ _)) hT (abs_nonneg _) hBGNN
        rw [setIntegral_const, smul_eq_mul] at hLe
        have hVol4 : 0 ≤ volume.real B4 := MeasureTheory.measureReal_nonneg
        have h1 : h_seq (φ n) < ε / (2 * (BG + 1) * (B₂ + 1) * (volume.real B4 + 1)) := hhnLt.trans_le (min_le_right _ _)
        have h2 : volume.real B4 * (BG * B₂) ≤ (BG + 1) * (B₂ + 1) * (volume.real B4 + 1) := by nlinarith only [hVol4, hBGNN, hB₂NN]
        have h4 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (BG + 1) * (B₂ + 1) * (volume.real B4 + 1))
        have h5 : (BG + 1) * (B₂ + 1) * (volume.real B4 + 1) * (ε / (2 * (BG + 1) * (B₂ + 1) * (volume.real B4 + 1))) = ε / 2 := by
          field_simp [(by linarith only [hBGNN] : BG + 1 ≠ 0), (by linarith only [hB₂NN] : B₂ + 1 ≠ 0),
            (by linarith only [hVol4] : volume.real B4 + 1 ≠ 0)]
        rw [h5] at h4
        have h6 : volume.real B4 * (BG * (B₂ * h_seq (φ n))) ≤ ((BG + 1) * (B₂ + 1) * (volume.real B4 + 1)) * h_seq (φ n) := by
          rw [show volume.real B4 * (BG * (B₂ * h_seq (φ n))) = (volume.real B4 * (BG * B₂)) * h_seq (φ n) by ring]
          exact mul_le_mul_of_nonneg_right h2 (hhPos _).le
        exact hLe.trans_lt (by linarith only [h6, h4, hε])
      exact tendsto_nhds_unique hLimL hLimR

set_option maxHeartbeats 1200000 in
/-- Helper 3 for `weakEL_to_classical_inverseHeight` (Pass 2 — Schauder `C^{1, α/2}` Upgrade):
Given `C^{0, α}` weak partial `F_y =ᵐ g_y` with pointwise ellipticity `c_lo ≤ -F_y ≤ c_hi` on
`ball p₀ (3.5 * R)`, upgrades any continuous weak partial `F_e` to `ContDiffOn ℝ 1 F_e (ball p₀ R)`. -/
private lemma weakEL_pass2_dir {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    {p₀ : ℝ × ℝ} {R : ℝ} (hRPos : 0 < R) (hClos8 : Metric.closedBall p₀ (8 * R) ⊆ Ω)
    {G v g_y F_y F_e : ℝ × ℝ → ℝ} {H_y : ℝ}
    (hGCont : ContinuousOn G Ω)
    (hvLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp v 2 (volume.restrict K))
    (hgyLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g_y 2 (volume.restrict K))
    (hgyBnd : ∀ᵐ p ∂volume.restrict Ω, c_lo ≤ -g_y p ∧ -g_y p ≤ c_hi)
    (hWeakDt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, v p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (1, 0)))
    (hWeakDy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (0, 1)))
    (hWeakEL : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p : ℝ × ℝ, (v p * fderiv ℝ φ p (1, 0) + inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1))) = 0)
    (hαPos : 0 < widmanExp (Real.pi ^ 2 / c_hi ^ 4) (Real.pi ^ 2 / c_lo ^ 4))
    (hαLe : widmanExp (Real.pi ^ 2 / c_hi ^ 4) (Real.pi ^ 2 / c_lo ^ 4) ≤ 1 / 2)
    (hHyNN : 0 ≤ H_y)
    (hFyHold : ∀ p ∈ Metric.ball p₀ (3.5 * R), ∀ q ∈ Metric.ball p₀ (3.5 * R),
      |F_y p - F_y q| ≤ H_y * dist p q ^ widmanExp (Real.pi ^ 2 / c_hi ^ 4) (Real.pi ^ 2 / c_lo ^ 4))
    (hFyAEgy : F_y =ᵐ[volume.restrict (Metric.ball p₀ (3.5 * R))] g_y)
    (hFyBndPt : ∀ p ∈ Metric.ball p₀ (3.5 * R), c_lo ≤ -F_y p ∧ -F_y p ≤ c_hi)
    (e : ℝ × ℝ) (he : e = (1, 0) ∨ e = (0, 1))
    (hFeCont : ContinuousOn F_e (Metric.ball p₀ (3.5 * R)))
    (hFeWeak : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball p₀ (3.5 * R) →
      (∫ p : ℝ × ℝ, F_e p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p e)) :
    ContDiffOn ℝ 1 F_e (Metric.ball p₀ R) := by
  have hchiPos : 0 < c_hi := hclo.trans_le hchi
  let lam : ℝ := Real.pi ^ 2 / c_hi ^ 4
  let Lam : ℝ := Real.pi ^ 2 / c_lo ^ 4
  have hlamPos : 0 < lam := by dsimp only [lam]; positivity
  have hlamLe : lam ≤ Lam := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hclo.le hchi 4)
  let α := widmanExp lam Lam
  let E₀ : ℝ := max (∫ p in Metric.ball p₀ (8 * R), (v p) ^ 2) (∫ p in Metric.ball p₀ (8 * R), (g_y p) ^ 2)
  have hE₀NN : 0 ≤ E₀ := le_trans (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _) (le_max_left _ _)
  let E_grad : ℝ := (80 * max 1 Lam / min 1 lam) / R ^ 2 * E₀
  have hEgradNN : 0 ≤ E_grad := by
    have hMinP : 0 < min 1 lam := lt_min zero_lt_one hlamPos
    have hMaxP : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [E_grad]; positivity
  have hDiffQuotPDE (e' : ℝ × ℝ) (he' : e' = (1, 0) ∨ e' = (0, 1)) {h : ℝ} (hhP : 0 < h) (hhL : h ≤ R / 4) :=
    weakEL_diffQuot_pde hΩ hclo hchi hRPos hClos8 hGCont hvLp hgyLp hgyBnd hWeakDt hWeakDy hWeakEL e' he' hhP hhL
  have hαLt2 : α < 2 := by change widmanExp lam Lam < 2; linarith only [hαLe]
  · -- Step size `h_seq n = R / (4 * (n + 2)) ≤ R / 4`:
      let h_seq (n : ℕ) : ℝ := R / (4 * ((n + 2 : ℕ) : ℝ))
      have hhPos (n : ℕ) : 0 < h_seq n := by dsimp only [h_seq]; positivity
      have hhLe (n : ℕ) : h_seq n ≤ R / 4 := by
        dsimp only [h_seq]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
        nlinarith only [hRPos, h1]
      have heNorm : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp [Prod.norm_def]
      let L_sec : ℝ := 4 * Real.pi ^ 2 * c_hi ^ 3 / c_lo ^ 8
      have hLsecNN : 0 ≤ L_sec := by dsimp only [L_sec]; positivity
      let H_a : ℝ := 2 * L_sec * H_y
      have hHaNN : 0 ≤ H_a := by dsimp only [H_a]; positivity
      let C_S : ℝ := schauderConst lam Lam α H_a 0 R E_grad
      let w_h (n : ℕ) (p : ℝ × ℝ) : ℝ := (G (p + h_seq n • e) - G p) / h_seq n
      have hSchauderN (n : ℕ) :
          0 ≤ C_S ∧
          ContDiffOn ℝ 1 (w_h n) (Metric.ball p₀ (1.5 * R)) ∧
          (∀ p ∈ Metric.ball p₀ (1.5 * R), |fderiv ℝ (w_h n) p (1, 0)| ≤ C_S ∧ |fderiv ℝ (w_h n) p (0, 1)| ≤ C_S) ∧
          (∀ p ∈ Metric.ball p₀ (1.5 * R), ∀ q ∈ Metric.ball p₀ (1.5 * R),
            |fderiv ℝ (w_h n) p (1, 0) - fderiv ℝ (w_h n) q (1, 0)| ≤ C_S * dist p q ^ (α / 2) ∧
            |fderiv ℝ (w_h n) p (0, 1) - fderiv ℝ (w_h n) q (0, 1)| ≤ C_S * dist p q ^ (α / 2)) := by
        obtain ⟨hwC, haM, haB, hPDEw, hL2w⟩ := hDiffQuotPDE e he (hhPos n) (hhLe n)
        let a'_h (p : ℝ × ℝ) : ℝ := inverseHeightSecant (F_y (p + h_seq n • e)) (F_y p)
        have hShift3 (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3 * R)) : p + h_seq n • e ∈ Metric.ball p₀ (3.5 * R) := by
          rw [Metric.mem_ball] at hp ⊢
          calc dist (p + h_seq n • e) p₀ ≤ dist (p + h_seq n • e) p + dist p p₀ := dist_triangle _ _ _
            _ < h_seq n + 3 * R := add_lt_add_of_le_of_lt (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos n).le, heNorm, mul_one]) hp
            _ < 3.5 * R := by linarith only [hhLe n, hRPos]
        have hB3Sub35 : Metric.ball p₀ (3 * R) ⊆ Metric.ball p₀ (3.5 * R) := Metric.ball_subset_ball (by linarith only [hRPos])
        have hB3Sub6 : Metric.ball p₀ (3 * R) ⊆ Metric.ball p₀ (6 * R) := Metric.ball_subset_ball (by linarith only [hRPos])
        have ha'Ge (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3 * R)) : lam ≤ a'_h p :=
          (inverseHeightSecant_bounds hclo (hFyBndPt _ (hShift3 p hp)).1 (hFyBndPt _ (hShift3 p hp)).2
            (hFyBndPt p (hB3Sub35 hp)).1 (hFyBndPt p (hB3Sub35 hp)).2).1
        have ha'Le (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3 * R)) : a'_h p ≤ Lam :=
          (inverseHeightSecant_bounds hclo (hFyBndPt _ (hShift3 p hp)).1 (hFyBndPt _ (hShift3 p hp)).2
            (hFyBndPt p (hB3Sub35 hp)).1 (hFyBndPt p (hB3Sub35 hp)).2).2
        have ha'Hold (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3 * R)) (q : ℝ × ℝ) (hq : q ∈ Metric.ball p₀ (3 * R)) :
            |a'_h p - a'_h q| ≤ H_a * dist p q ^ α := by
          have h1 := inverseHeightSecant_lipschitz hclo
            (hFyBndPt _ (hShift3 p hp)).1 (hFyBndPt _ (hShift3 p hp)).2 (hFyBndPt p (hB3Sub35 hp)).1 (hFyBndPt p (hB3Sub35 hp)).2
            (hFyBndPt _ (hShift3 q hq)).1 (hFyBndPt _ (hShift3 q hq)).2 (hFyBndPt q (hB3Sub35 hq)).1 (hFyBndPt q (hB3Sub35 hq)).2
          have h2 := hFyHold (p + h_seq n • e) (hShift3 p hp) (q + h_seq n • e) (hShift3 q hq)
          have h3 := hFyHold p (hB3Sub35 hp) q (hB3Sub35 hq)
          rw [dist_add_right] at h2
          calc |a'_h p - a'_h q| ≤ L_sec * (|F_y (p + h_seq n • e) - F_y (q + h_seq n • e)| + |F_y p - F_y q|) := h1
            _ ≤ L_sec * (H_y * dist p q ^ α + H_y * dist p q ^ α) := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hLsecNN
            _ = H_a * dist p q ^ α := by dsimp only [H_a]; ring
        -- Replace `a_h` by `a'_h` in `hPDEw` on `ball p₀ (3 * R)` since `a_h =ᵐ a'_h` on `ball p₀ (3 * R)`!
        have haEqAE : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ (3 * R)),
            inverseHeightSecant (g_y (p + h_seq n • e)) (g_y p) = a'_h p := by
          have h1 : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ (3 * R)), F_y p = g_y p :=
            ae_restrict_of_ae_restrict_of_subset hB3Sub35 hFyAEgy
          have h2 : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ (3 * R)), F_y (p + h_seq n • e) = g_y (p + h_seq n • e) := by
            rw [ae_restrict_iff' measurableSet_ball]
            have hA : ∀ᵐ q ∂volume, q ∈ Metric.ball p₀ (3.5 * R) → F_y q = g_y q := (ae_restrict_iff' measurableSet_ball).mp hFyAEgy
            filter_upwards [(measurePreserving_add_right volume (h_seq n • e)).quasiMeasurePreserving.ae hA] with p hp hp3
            exact hp (hShift3 p hp3)
          filter_upwards [h1, h2] with p hp1 hp2; dsimp only [a'_h]; rw [hp1, hp2]
        have hPDE' : IsWeakDivEllipticRHS (Metric.ball p₀ (3 * R)) a'_h (fun _ => 0) (fun _ => 0)
            (w_h n) (fun p => (v (p + h_seq n • e) - v p) / h_seq n) (fun p => (g_y (p + h_seq n • e) - g_y p) / h_seq n) := by
          refine ⟨fun K hK hKSub => hPDEw.w_memLp K hK (hKSub.trans hB3Sub6),
            fun K hK hKSub => hPDEw.gt_memLp K hK (hKSub.trans hB3Sub6),
            fun K hK hKSub => hPDEw.gy_memLp K hK (hKSub.trans hB3Sub6),
            fun ψ h1 h2 h3 => hPDEw.weak_dt ψ h1 h2 (h3.trans hB3Sub6),
            fun ψ h1 h2 h3 => hPDEw.weak_dy ψ h1 h2 (h3.trans hB3Sub6),
            fun ψ h1 h2 h3 => ?_⟩
          rw [← hPDEw.weak_pde ψ h1 h2 (h3.trans hB3Sub6)]
          refine integral_congr_ae ?_
          have hAE3 : ∀ᵐ p ∂volume, p ∈ Metric.ball p₀ (3 * R) →
              inverseHeightSecant (g_y (p + h_seq n • e)) (g_y p) = a'_h p :=
            (ae_restrict_iff' measurableSet_ball).mp haEqAE
          filter_upwards [hAE3] with p hp
          by_cases hp3 : p ∈ Metric.ball p₀ (3 * R)
          · rw [hp hp3]
          · have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp3 (h3 (tsupport_fderiv_subset ℝ h'))
            simp [h0]
        have hEnergyN : ∀ p ∈ Metric.ball p₀ (1.5 * R),
            (∫ q in Metric.ball p R, (((v (q + h_seq n • e) - v q) / h_seq n) ^ 2 +
              ((g_y (q + h_seq n • e) - g_y q) / h_seq n) ^ 2)) ≤ E_grad := fun p hp => by
          have hClos2 : Metric.closedBall p (2 * R) ⊆ Metric.ball p₀ (6 * R) := fun q hq => by
            rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
            calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
              _ < 2 * R + 1.5 * R := add_lt_add_of_le_of_lt hq hp
              _ < 6 * R := by linarith only [hRPos]
          have hCacc := weak_caccioppoli_ball Metric.isOpen_ball hRPos (by linarith only [hRPos] : R < 2 * R)
            hlamPos hlamLe hClos2 haM haB hwC hPDEw 0
          rw [show 2 * R - R = R by ring] at hCacc
          refine hCacc.trans (mul_le_mul_of_nonneg_left ?_ (by
            have h1 : 0 < min 1 lam := lt_min zero_lt_one hlamPos
            have h2 : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            positivity))
          have hClos6Shift : ∀ q ∈ Metric.closedBall p₀ (6 * R), q + h_seq n • e ∈ Ω := fun q hq =>
            hClos8 (by
              rw [Metric.mem_closedBall] at hq ⊢
              calc dist (q + h_seq n • e) p₀ ≤ dist (q + h_seq n • e) q + dist q p₀ := dist_triangle _ _ _
                _ ≤ h_seq n + 6 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos n).le, heNorm, mul_one]) hq
                _ ≤ 8 * R := by linarith only [hhLe n, hRPos])
          have hIntW6 : IntegrableOn (fun q => ((G (q + h_seq n • e) - G q) / h_seq n) ^ 2) (Metric.ball p₀ (6 * R)) :=
            ((((((hGCont.comp (continuousOn_id.add continuousOn_const) hClos6Shift).sub
              (hGCont.mono ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8))).div_const _).pow 2)).integrableOn_compact
              (isCompact_closedBall p₀ (6 * R))).mono_set Metric.ball_subset_closedBall
          have hEq0 : (∫ q in Metric.ball p (2 * R) \ Metric.ball p R, ((G (q + h_seq n • e) - G q) / h_seq n - 0) ^ 2) =
              ∫ q in Metric.ball p (2 * R) \ Metric.ball p R, ((G (q + h_seq n • e) - G q) / h_seq n) ^ 2 := by simp
          rw [hEq0]
          exact (setIntegral_mono_set hIntW6 (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall (diff_subset.trans (Metric.ball_subset_closedBall.trans hClos2)))).trans hL2w
        have hSch := schauder_interior_holder_of_weakDivElliptic Metric.isOpen_ball hlamPos hlamLe hαPos hαLt2
          hHaNN le_rfl hRPos hEgradNN (fun p hp q hq => by
            rw [Metric.mem_ball] at hp ⊢; rw [Metric.mem_closedBall] at hq
            calc dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle _ _ _
              _ < R + 1.5 * R := add_lt_add_of_le_of_lt hq hp
              _ < 3 * R := by linarith only [hRPos])
          ha'Ge ha'Le ha'Hold (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) (hwC.mono hB3Sub6) hPDE' hEnergyN
        exact ⟨hSch.1, hSch.2.1, hSch.2.2.2.2.1, hSch.2.2.2.2.2⟩
      have hCSNN : 0 ≤ C_S := (hSchauderN 0).1
      -- Extract a common subsequence along which `w_h n → F_e` AND `∇(w_h n) → (g_et, g_ey)` uniformly on `ball p₀ R`!
      -- First show `w_h n → F_e` uniformly on `ball p₀ R` along a subsequence (from `hDirPass1`? Even better:
      -- `w_h n` is ALSO uniformly bounded + Lipschitz with constant `2 C_S` on `ball p₀ R`, OR extract a 3-way subsequence `(w_h, ∂_t w_h, ∂_y w_h)`!)
      have hWhBnd : ∃ M_w ≥ 0, ∀ n, ∀ p ∈ Metric.ball p₀ R, |w_h n p| ≤ M_w := by
        let C_w := widmanConst lam Lam
        have hWN (n : ℕ) := by
          obtain ⟨hwC, haM, haB, hPDEw, hL2w⟩ := hDiffQuotPDE e he (hhPos n) (hhLe n)
          refine weak_widman_holder Metric.isOpen_ball Metric.isOpen_ball hlamPos hlamLe hRPos hEgradNN hE₀NN
            (fun x hx q hq => by rw [Metric.mem_ball] at hx ⊢; rw [Metric.mem_closedBall] at hq; linarith only [dist_triangle q x p₀, hq, hx, hRPos])
            haM haB hwC hPDEw (fun x hx => by
              have hClos2 : Metric.closedBall x (2 * R) ⊆ Metric.ball p₀ (6 * R) := fun q hq => by
                rw [Metric.mem_ball] at hx ⊢; rw [Metric.mem_closedBall] at hq; linarith only [dist_triangle q x p₀, hq, hx, hRPos]
              have hCacc := weak_caccioppoli_ball Metric.isOpen_ball hRPos (by linarith only [hRPos] : R < 2 * R)
                hlamPos hlamLe hClos2 haM haB hwC hPDEw 0
              rw [show 2 * R - R = R by ring] at hCacc
              refine hCacc.trans (mul_le_mul_of_nonneg_left ?_ (by have := lt_min zero_lt_one hlamPos; have := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam); positivity))
              have hClos6Shift : ∀ q ∈ Metric.closedBall p₀ (6 * R), q + h_seq n • e ∈ Ω := fun q hq =>
                hClos8 (by rw [Metric.mem_closedBall] at hq ⊢; calc dist (q + h_seq n • e) p₀ ≤ dist (q + h_seq n • e) q + dist q p₀ := dist_triangle _ _ _
                  _ ≤ h_seq n + 6 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos n).le, heNorm, mul_one]) hq
                  _ ≤ 8 * R := by linarith only [hhLe n, hRPos])
              have hIntW6 : IntegrableOn (fun q => ((G (q + h_seq n • e) - G q) / h_seq n) ^ 2) (Metric.ball p₀ (6 * R)) :=
                ((((((hGCont.comp (continuousOn_id.add continuousOn_const) hClos6Shift).sub
                  (hGCont.mono ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8))).div_const _).pow 2)).integrableOn_compact
                  (isCompact_closedBall p₀ (6 * R))).mono_set Metric.ball_subset_closedBall
              simpa only [sub_zero] using (setIntegral_mono_set hIntW6 (Eventually.of_forall fun _ => sq_nonneg _)
                (Eventually.of_forall (diff_subset.trans (Metric.ball_subset_closedBall.trans hClos2)))).trans hL2w)
            (fun x hx => by
              have hClos6Shift : ∀ q ∈ Metric.closedBall p₀ (6 * R), q + h_seq n • e ∈ Ω := fun q hq =>
                hClos8 (by rw [Metric.mem_closedBall] at hq ⊢; calc dist (q + h_seq n • e) p₀ ≤ dist (q + h_seq n • e) q + dist q p₀ := dist_triangle _ _ _
                  _ ≤ h_seq n + 6 * R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos n).le, heNorm, mul_one]) hq
                  _ ≤ 8 * R := by linarith only [hhLe n, hRPos])
              have hIntW6 : IntegrableOn (fun q => ((G (q + h_seq n • e) - G q) / h_seq n) ^ 2) (Metric.ball p₀ (6 * R)) :=
                ((((((hGCont.comp (continuousOn_id.add continuousOn_const) hClos6Shift).sub
                  (hGCont.mono ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8))).div_const _).pow 2)).integrableOn_compact
                  (isCompact_closedBall p₀ (6 * R))).mono_set Metric.ball_subset_closedBall
              have hSubX : Metric.ball x R ⊆ Metric.ball p₀ (6 * R) := fun q hq => by
                rw [Metric.mem_ball] at hx hq ⊢; linarith only [dist_triangle q x p₀, hq, hx, hRPos]
              exact (setIntegral_mono_set hIntW6 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hSubX)).trans hL2w)
        exact ⟨C_w * Real.sqrt E_grad + (2 * R)⁻¹ * Real.sqrt E₀,
          add_nonneg (mul_nonneg (hWN 0).2.2.1 (Real.sqrt_nonneg _)) (by positivity),
          fun n p hp => (hWN n).2.2.2.1 p hp⟩
      obtain ⟨M_w, hMwNN, hWhSup⟩ := hWhBnd
      -- Since `w_h n` is `C¹` on convex `ball p₀ (1.5 * R)` with `|∂_t w_h|, |∂_y w_h| ≤ C_S`, it is `2 * C_S`-Lipschitz on `ball p₀ R`!
      have hWhLip (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ R) (q : ℝ × ℝ) (hq : q ∈ Metric.ball p₀ R) :
          |w_h n p - w_h n q| ≤ (2 * C_S) * dist p q ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        have hSeg : ∀ s ∈ Icc (0 : ℝ) 1, q + s • (p - q) ∈ Metric.ball p₀ (1.5 * R) := fun s hs => by
          have hC := (convex_ball p₀ R) hq hp (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
          have hEq : (1 - s) • q + s • p = q + s • (p - q) := by ext <;> simp <;> ring
          rw [hEq] at hC; exact Metric.ball_subset_ball (by linarith only [hRPos]) hC
        have hFTC : w_h n p - w_h n q = ∫ s in (0 : ℝ)..1, fderiv ℝ (w_h n) (q + s • (p - q)) (p - q) := by
          symm
          refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => w_h n (q + s • (p - q)))
            (fun s hs => ?_) ?_).trans (by simp)
          · rw [Set.uIcc_of_le zero_le_one] at hs
            have hD1 := (((hSchauderN n).2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hSeg s hs))).differentiableAt one_ne_zero).hasFDerivAt
            have hD2 : HasDerivAt (fun r : ℝ => q + r • (p - q)) (p - q) s := by
              simpa only [zero_add,one_smul,Pi.add_def,id_eq] using (hasDerivAt_const s q).add ((hasDerivAt_id s).smul_const (p - q))
            exact hD1.comp_hasDerivAt s hD2
          · refine ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le zero_le_one]
              have hFC : ContinuousOn (fun x => fderiv ℝ (w_h n) x (p - q)) (Metric.ball p₀ (1.5 * R)) :=
                (((hSchauderN n).2.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply continuousOn_const)
              exact hFC.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hSeg)
        rw [hFTC]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hIntF : IntervalIntegrable (fun s => fderiv ℝ (w_h n) (q + s • (p - q)) (p - q)) volume 0 1 :=
          ContinuousOn.intervalIntegrable (by
            rw [Set.uIcc_of_le zero_le_one]
            have hFC : ContinuousOn (fun x => fderiv ℝ (w_h n) x (p - q)) (Metric.ball p₀ (1.5 * R)) :=
              (((hSchauderN n).2.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply continuousOn_const)
            exact hFC.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hSeg)
        have hLe := intervalIntegral.integral_mono_on zero_le_one hIntF.abs (intervalIntegrable_const (c := 2 * C_S * dist p q)) fun s hs => by
          have hVec : p - q = (p.1 - q.1) • ((1 : ℝ), (0 : ℝ)) + (p.2 - q.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          have hSplit : fderiv ℝ (w_h n) (q + s • (p - q)) (p - q) =
              (p.1 - q.1) * fderiv ℝ (w_h n) (q + s • (p - q)) (1, 0) +
              (p.2 - q.2) * fderiv ℝ (w_h n) (q + s • (p - q)) (0, 1) := by
            have hApp := congrArg (fderiv ℝ (w_h n) (q + s • (p - q))) hVec
            rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hApp
          rw [hSplit]
          have hB := (hSchauderN n).2.2.1 _ (hSeg s hs)
          have hd1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
          have hd2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
          have hT1 : |(p.1 - q.1) * fderiv ℝ (w_h n) (q + s • (p - q)) (1, 0)| ≤ dist p q * C_S := by
            rw [abs_mul]; exact mul_le_mul hd1 hB.1 (abs_nonneg _) dist_nonneg
          have hT2 : |(p.2 - q.2) * fderiv ℝ (w_h n) (q + s • (p - q)) (0, 1)| ≤ dist p q * C_S := by
            rw [abs_mul]; exact mul_le_mul hd2 hB.2 (abs_nonneg _) dist_nonneg
          exact (abs_add_le _ _).trans (by linarith only [hT1, hT2])
        simpa using hLe
      -- Extract a common subsequence `φ` on `ball p₀ R` where `w_h (φ n) → w_lim`, `∂_t (w_h (φ n)) → g_et`, `∂_y (w_h (φ n)) → g_ey` uniformly!
      let M_comb := max M_w (2 * C_S)
      have hMcombNN : 0 ≤ M_comb := hMwNN.trans (le_max_left _ _)
      obtain ⟨φ₀, w_lim, hφ₀Mono, hwLimBd, hwLimHold, hwLimUnif⟩ :=
        exists_subseq_unif_of_holder_ball hRPos zero_lt_one hMcombNN w_h
          (fun n p hp => (hWhSup n p hp).trans (le_max_left _ _))
          (fun n p hp q hq => (hWhLip n p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      obtain ⟨φ₁, g_et, hφ₁Mono, _, hgetHold, hgetUnif⟩ :=
        exists_subseq_unif_of_holder_ball hRPos (half_pos hαPos) hCSNN (fun n p => fderiv ℝ (w_h (φ₀ n)) p (1, 0))
          (fun n p hp => ((hSchauderN (φ₀ n)).2.2.1 p (Metric.ball_subset_ball (by linarith only [hRPos]) hp)).1)
          (fun n p hp q hq => ((hSchauderN (φ₀ n)).2.2.2 p (Metric.ball_subset_ball (by linarith only [hRPos]) hp)
            q (Metric.ball_subset_ball (by linarith only [hRPos]) hq)).1)
      obtain ⟨φ₂, g_ey, hφ₂Mono, _, hgeyHold, hgeyUnif⟩ :=
        exists_subseq_unif_of_holder_ball hRPos (half_pos hαPos) hCSNN (fun n p => fderiv ℝ (w_h (φ₀ (φ₁ n))) p (0, 1))
          (fun n p hp => ((hSchauderN (φ₀ (φ₁ n))).2.2.1 p (Metric.ball_subset_ball (by linarith only [hRPos]) hp)).2)
          (fun n p hp q hq => ((hSchauderN (φ₀ (φ₁ n))).2.2.2 p (Metric.ball_subset_ball (by linarith only [hRPos]) hp)
            q (Metric.ball_subset_ball (by linarith only [hRPos]) hq)).2)
      let φ : ℕ → ℕ := fun n => φ₀ (φ₁ (φ₂ n))
      have hContOfHold {g : ℝ × ℝ → ℝ} {γ H : ℝ} (hγ : 0 < γ) (hH : 0 ≤ H)
          (hgH : ∀ p ∈ Metric.ball p₀ R, ∀ q ∈ Metric.ball p₀ R, |g p - g q| ≤ H * dist p q ^ γ) :
          ContinuousOn g (Metric.ball p₀ R) := fun p hp => Metric.continuousWithinAt_iff.mpr fun ε hε => by
        let δ : ℝ := (ε / (H + 1)) ^ (1 / γ)
        refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε (by linarith only [hH])) _, fun q hq hD => ?_⟩
        rw [Real.dist_eq]
        have h2 : dist q p ^ γ ≤ ε / (H + 1) := by
          calc dist q p ^ γ ≤ δ ^ γ := Real.rpow_le_rpow dist_nonneg hD.le hγ.le
            _ = ε / (H + 1) := by dsimp only [δ]; rw [← Real.rpow_mul (div_pos hε (by linarith only [hH])).le, one_div_mul_cancel hγ.ne', Real.rpow_one]
        have h3 : H * (ε / (H + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hH])]; nlinarith only [hε]
        exact ((hgH q hq p hp).trans (mul_le_mul_of_nonneg_left h2 hH)).trans_lt h3
      have hwLimCont : ContinuousOn w_lim (Metric.ball p₀ R) := hContOfHold zero_lt_one hMcombNN hwLimHold
      have hgetCont : ContinuousOn g_et (Metric.ball p₀ R) := hContOfHold (half_pos hαPos) hCSNN hgetHold
      have hgeyCont : ContinuousOn g_ey (Metric.ball p₀ R) := hContOfHold (half_pos hαPos) hCSNN hgeyHold
      -- Identify `w_lim = F_e` pointwise on `ball p₀ R` (both are continuous and satisfy the same weak derivative against `G`!):
      have hwLimEqFe : ∀ p ∈ Metric.ball p₀ R, w_lim p = F_e p := by
        -- First show `∫ w_lim * ψ = -(∫ G * ∂_e ψ)` = `∫ F_e * ψ` for all `ψ ∈ C^∞_c(ball p₀ R)`:
        have hWeakEq (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hSupp : HasCompactSupport ψ)
            (hSub : tsupport ψ ⊆ Metric.ball p₀ R) :
            (∫ p : ℝ × ℝ, (w_lim p - F_e p) * ψ p) = 0 := by
          -- Reuse `hWeakDt`/`hWeakDy`: for each `n`, `∫ w_h (φ n) * ψ = ∫ (v or g_y) ...` NO, directly:
          -- `∫ w_h (φ n) * ψ = ∫ G * (ψ(· - h e) - ψ) / h → -(∫ G * ∂_e ψ) = ∫ F_e * ψ`!
          -- Wait: even simpler! `w_lim` and `F_e` are BOTH limits of subsequences of `w_h` (wait: `F_e` already satisfies `hFeWeak`!).
          -- Check: for `ψ ∈ C^∞_c(ball p₀ R)`, `∫ w_h (φ n) * ψ = ∫ G * (ψ(· - h e) - ψ) / h`!
          -- And `∫ G * (ψ(· - h e) - ψ) / h` can be written as `-(∫ (if e=(1,0) then v else g_y) * (∫_0^1 ψ(· - s h e) ds))` — OR just copy the 15-line uniform limit `∫ w_h (φ n) * ψ → ∫ w_lim * ψ` AND `→ -(∫ G * ∂_e ψ)`!
          let K := tsupport ψ
          have hKComp : IsCompact K := hSupp.isCompact
          have hψC : Continuous ψ := hψ.continuous
          have hψeC : Continuous (fun p => fderiv ℝ ψ p e) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
          obtain ⟨Mψ, hMψ⟩ := (hKComp.image hψC.norm).bddAbove
          have hLim1 : Tendsto (fun n => ∫ p : ℝ × ℝ, w_h (φ n) p * ψ p) atTop (𝓝 (∫ p : ℝ × ℝ, w_lim p * ψ p)) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            let Bψ := max Mψ 0 + 1
            have hBψPos : 0 < Bψ := by dsimp only [Bψ]; linarith only [le_max_right Mψ 0]
            obtain ⟨N, hN⟩ := hwLimUnif (ε / (2 * Bψ * (volume.real K + 1))) (by positivity)
            refine ⟨N, fun n hn => ?_⟩
            have hOut {f : ℝ × ℝ → ℝ} : (∫ p : ℝ × ℝ, f p * ψ p) = ∫ p in K, f p * ψ p :=
              (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun p hp => by
                rw [image_eq_zero_of_notMem_tsupport (f := ψ) hp, mul_zero]).symm
            rw [Real.dist_eq, hOut, hOut]
            have hI1 : IntegrableOn (fun p => w_h (φ n) p * ψ p) K :=
              ((((hSchauderN (φ n)).2.1.continuousOn.mono (hSub.trans (Metric.ball_subset_ball (by linarith only [hRPos])))).mul hψC.continuousOn).integrableOn_compact hKComp)
            have hI2 : IntegrableOn (fun p => w_lim p * ψ p) K := ((hwLimCont.mono hSub).mul hψC.continuousOn).integrableOn_compact hKComp
            rw [← integral_sub hI1 hI2, ← Real.norm_eq_abs]
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
            have hLe := setIntegral_mono_on (hI1.sub hI2).norm (g := fun _ => ε / (2 * Bψ * (volume.real K + 1)) * Bψ) (integrableOn_const (hs := hKComp.measure_lt_top.ne)) hKComp.measurableSet fun p hp => by
              dsimp only [Pi.sub_apply]; rw [← sub_mul, Real.norm_eq_abs, abs_mul]
              have hIdx : N ≤ φ₁ (φ₂ n) := hn.trans ((hφ₂Mono.id_le n).trans (hφ₁Mono.id_le (φ₂ n)))
              exact mul_le_mul (hN (φ₁ (φ₂ n)) hIdx p (hSub hp)) ((hMψ ⟨p, hp, rfl⟩).trans (by dsimp only [Bψ]; linarith only [le_max_left Mψ 0])) (abs_nonneg _) (by positivity)
            rw [setIntegral_const, smul_eq_mul] at hLe
            have hVolK : 0 ≤ volume.real K := MeasureTheory.measureReal_nonneg
            have hS : volume.real K * (ε / (2 * Bψ * (volume.real K + 1)) * Bψ) = (ε / 2) * (volume.real K / (volume.real K + 1)) := by
              field_simp [hBψPos.ne', (by linarith only [hVolK] : volume.real K + 1 ≠ 0)]
            have hLt : volume.real K * (ε / (2 * Bψ * (volume.real K + 1)) * Bψ) < ε := by
              rw [hS]; nlinarith only [(div_le_one (by linarith only [hVolK])).mpr (by linarith : volume.real K ≤ volume.real K + 1), hε]
            exact hLe.trans_lt hLt
          -- Also `∫ w_h (φ n) * ψ → ∫ F_e * ψ` (since `∫ w_h (φ n) * ψ = ∫ (v or g_y) * ...` — use FTC on `ψ`!):
          have hLim2 : Tendsto (fun n => ∫ p : ℝ × ℝ, w_h (φ n) p * ψ p) atTop (𝓝 (∫ p : ℝ × ℝ, F_e p * ψ p)) := by
            rw [hFeWeak ψ hψ hSupp (hSub.trans (Metric.ball_subset_ball (by linarith only [hRPos])))]
            -- `∫ w_h (φ n) * ψ = ∫ G * ((ψ(· - h e) - ψ) / h) → -(∫ G * ∂_e ψ)`:
            have hψeCD2 : ContDiff ℝ (2 : ℕ∞) (fun q => fderiv ℝ ψ q e) :=
              (hψ.fderiv_right (m := (2 : ℕ∞)) (by exact_mod_cast (le_top : (3 : ℕ∞) ≤ ⊤))).clm_apply contDiff_const
            have hψ2Cont : Continuous (fun p => fderiv ℝ (fun q => fderiv ℝ ψ q e) p e) :=
              (hψeCD2.continuous_fderiv (by norm_num)).clm_apply continuous_const
            have hψ2Supp : HasCompactSupport (fun p => fderiv ℝ (fun q => fderiv ℝ ψ q e) p e) :=
              (((hSupp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ e).map_zero).fderiv ℝ).comp_left
                (ContinuousLinearMap.apply ℝ ℝ e).map_zero
            obtain ⟨M₂, hM₂⟩ := (hψ2Supp.isCompact.image hψ2Cont.norm).bddAbove
            let B₂ := max M₂ 0
            have hB₂NN : 0 ≤ B₂ := le_max_right M₂ 0
            have hψ2Bd (p : ℝ × ℝ) : |fderiv ℝ (fun q => fderiv ℝ ψ q e) p e| ≤ B₂ := by
              by_cases hp : p ∈ tsupport (fun q => fderiv ℝ (fun x => fderiv ℝ ψ x e) q e)
              · exact (hM₂ ⟨p, hp, rfl⟩).trans (le_max_left M₂ 0)
              · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact hB₂NN
            have hTaylor (h : ℝ) (hhNe : h ≠ 0) (p : ℝ × ℝ) : |(ψ (p - h • e) - ψ p) / h + fderiv ℝ ψ p e| ≤ B₂ * |h| := by
              have hFTC1 : (ψ (p - h • e) - ψ p) / h = -(∫ s in (0 : ℝ)..1, fderiv ℝ ψ (p - (s * h) • e) e) := by
                have hL : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ψ (p - (t * h) • e)) (-(h * fderiv ℝ ψ (p - (s * h) • e) e)) s := fun s _ => by
                  have hd1 := (hψ.differentiable (by simp) (p - (s * h) • e)).hasFDerivAt
                  have hd2 : HasDerivAt (fun t : ℝ => p - (t * h) • e) (-(h • e)) s := by
                    have hd0 : HasDerivAt (fun t : ℝ => t * h) h s := by simpa only [one_mul,id_eq] using (hasDerivAt_id s).mul_const h
                    simpa only [Pi.sub_def,zero_sub] using (hasDerivAt_const s p).sub (hd0.smul_const e)
                  have hC := hd1.comp_hasDerivAt s hd2
                  rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul, smul_eq_mul] at hC; exact hC
                have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hL
                  (((continuous_const.mul (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).neg).intervalIntegrable 0 1)
                simp only [one_mul, zero_mul, zero_smul, sub_zero] at h1
                rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
                exact (div_eq_iff hhNe).mpr (by linarith only [h1])
              have hSubI : IntervalIntegrable (fun s : ℝ => fderiv ℝ ψ (p - (s * h) • e) e) volume 0 1 :=
                (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const))).intervalIntegrable 0 1
              rw [hFTC1, show -(∫ s in (0 : ℝ)..1, fderiv ℝ ψ (p - (s * h) • e) e) + fderiv ℝ ψ p e =
                  ∫ s in (0 : ℝ)..1, (fderiv ℝ ψ p e - fderiv ℝ ψ (p - (s * h) • e) e) by
                rw [intervalIntegral.integral_sub intervalIntegrable_const hSubI]; simp; ring]
              refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
              have hDiffBd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |fderiv ℝ ψ p e - fderiv ℝ ψ (p - (s * h) • e) e| ≤ B₂ * |h| := by
                have hL2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
                    HasDerivAt (fun τ : ℝ => fderiv ℝ ψ (p - (τ * (s * h)) • e) e)
                      (-((s * h) * fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e)) t := fun t _ => by
                  have hd1 := (hψeCD2.differentiable (by norm_num) (p - (t * (s * h)) • e)).hasFDerivAt
                  have hd2 : HasDerivAt (fun τ : ℝ => p - (τ * (s * h)) • e) (-((s * h) • e)) t := by
                    have hd0 : HasDerivAt (fun τ : ℝ => τ * (s * h)) (s * h) t := by simpa only [one_mul,id_eq] using (hasDerivAt_id t).mul_const (s * h)
                    simpa only [Pi.sub_def,zero_sub] using (hasDerivAt_const t p).sub (hd0.smul_const e)
                  have hC := hd1.comp_hasDerivAt t hd2
                  rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul, smul_eq_mul] at hC; exact hC
                have hC2 : Continuous (fun t : ℝ => -((s * h) * fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e)) :=
                  (continuous_const.mul (hψ2Cont.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).neg
                have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) hL2 (hC2.intervalIntegrable 0 1)
                simp only [one_mul, zero_mul, zero_smul, sub_zero] at h2
                rw [abs_sub_comm, ← h2]
                refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
                simpa using intervalIntegral.integral_mono_on zero_le_one (hC2.abs.intervalIntegrable 0 1)
                  (intervalIntegrable_const (μ := volume) (c := B₂ * |h|)) fun t _ => by
                  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hs.1]
                  calc s * |h| * |fderiv ℝ (fun q => fderiv ℝ ψ q e) (p - (t * (s * h)) • e) e|
                      ≤ 1 * |h| * B₂ := mul_le_mul (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h)) (hψ2Bd _) (abs_nonneg _) (by positivity)
                    _ = B₂ * |h| := by ring
              simpa using intervalIntegral.integral_mono_on zero_le_one
                ((continuous_const.sub (hψeC.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)))).abs.intervalIntegrable 0 1)
                (intervalIntegrable_const (μ := volume) (c := B₂ * |h|)) hDiffBd
            let B2 := Metric.closedBall p₀ (2 * R)
            have hClos2 : B2 ⊆ Ω := (Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8
            obtain ⟨MG, hMG⟩ := ((isCompact_closedBall p₀ (2 * R)).image_of_continuousOn (hGCont.mono hClos2).norm).bddAbove
            let BG := max MG 0
            have hBGNN : 0 ≤ BG := le_max_right MG 0
            rw [Metric.tendsto_atTop]; intro ε hε
            have hφMono : StrictMono φ := hφ₀Mono.comp (hφ₁Mono.comp hφ₂Mono)
            have hhTend0 : Tendsto h_seq atTop (𝓝 0) := by
              have hEq : h_seq = fun n : ℕ => (R / 4) / ((n + 2 : ℕ) : ℝ) := funext fun n => by dsimp only [h_seq]; ring
              rw [hEq]; exact (tendsto_const_div_atTop_nhds_zero_nat (R / 4)).comp (tendsto_add_atTop_nat 2)
            let η := min (R / 4) (ε / (2 * (BG + 1) * (B₂ + 1) * (volume.real B2 + 1)))
            obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hhTend0.comp hφMono.tendsto_atTop)) η (lt_min (by positivity) (div_pos hε (by positivity)))
            refine ⟨N, fun n hn => ?_⟩
            have hhnLt : h_seq (φ n) < η := by
              have h := hN n hn; dsimp only [Function.comp_apply] at h; rwa [Real.dist_eq, sub_zero, abs_of_pos (hhPos _)] at h
            have hIBP : (∫ p : ℝ × ℝ, w_h (φ n) p * ψ p) = ∫ p : ℝ × ℝ, G p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n)) := by
              have hShiftK : ∀ p ∈ K, p + h_seq (φ n) • e ∈ Ω := fun p hp =>
                hClos8 (by have hb := Metric.mem_ball.mp (hSub hp); rw [Metric.mem_closedBall]
                           calc dist (p + h_seq (φ n) • e) p₀ ≤ dist (p + h_seq (φ n) • e) p + dist p p₀ := dist_triangle _ _ _
                             _ ≤ h_seq (φ n) + R := add_le_add (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hhPos _).le, heNorm, mul_one]) hb.le
                             _ ≤ 8 * R := by linarith only [hhLe (φ n), hRPos])
              have hI1 : Integrable (fun p => G (p + h_seq (φ n) • e) * ψ p) volume := by
                have hOn : IntegrableOn (fun p => G (p + h_seq (φ n) • e) * ψ p) K :=
                  ((hGCont.comp (continuousOn_id.add continuousOn_const) hShiftK).mul hψC.continuousOn).integrableOn_compact hKComp
                refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
                by_cases hp : p ∈ K; · rw [Set.indicator_of_mem hp]
                · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
              have hI2 : Integrable (fun p => G p * ψ p) volume := by
                have hOn : IntegrableOn (fun p => G p * ψ p) K :=
                  ((hGCont.mono (hSub.trans (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith only [hRPos])).trans hClos8)))).mul hψC.continuousOn).integrableOn_compact hKComp
                refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
                by_cases hp : p ∈ K; · rw [Set.indicator_of_mem hp]
                · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
              have hI1' : Integrable (fun p => G p * ψ (p - h_seq (φ n) • e)) volume := by
                simpa only [sub_add_cancel] using hI1.comp_sub_right (h_seq (φ n) • e)
              have hEq1 : (fun p => w_h (φ n) p * ψ p) = fun p => (h_seq (φ n))⁻¹ * (G (p + h_seq (φ n) • e) * ψ p - G p * ψ p) :=
                funext fun p => by dsimp only [w_h]; ring
              have hEq2 : (fun p => G p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n))) =
                  fun p => (h_seq (φ n))⁻¹ * (G p * ψ (p - h_seq (φ n) • e) - G p * ψ p) := funext fun p => by ring
              rw [hEq1, hEq2, integral_const_mul, integral_const_mul, integral_sub hI1 hI2, integral_sub hI1' hI2]
              congr 2; simpa only [sub_add_cancel] using (MeasureTheory.integral_sub_right_eq_self (μ := volume)
                (fun p : ℝ × ℝ => G (p + h_seq (φ n) • e) * ψ p) (h_seq (φ n) • e)).symm
            rw [Real.dist_eq, hIBP, sub_neg_eq_add]
            have hSupp1 : ∀ p ∉ B2, G p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n)) = 0 := fun p hp => by
              have h1 : ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hRPos]) (hSub h')))
              have h2 : ψ (p - h_seq (φ n) • e) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
                apply hp; rw [Metric.mem_closedBall]; have hb := Metric.mem_ball.mp (hSub h')
                calc dist p p₀ ≤ dist p (p - h_seq (φ n) • e) + dist (p - h_seq (φ n) • e) p₀ := dist_triangle _ _ _
                  _ ≤ h_seq (φ n) + R := add_le_add (by rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (hhPos _).le, heNorm, mul_one]) hb.le
                  _ ≤ 2 * R := by linarith only [hhLe (φ n), hRPos]
              rw [h1, h2]; simp
            have hSupp2 : ∀ p ∉ B2, G p * fderiv ℝ ψ p e = 0 := fun p hp => by
              have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
                hp (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hRPos]) (hSub (tsupport_fderiv_subset ℝ h'))))
              simp [h0]
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp2]
            have hJ1 : IntegrableOn (fun p => G p * ((ψ (p - h_seq (φ n) • e) - ψ p) / h_seq (φ n))) B2 :=
              ((hGCont.mono hClos2).mul (((hψC.comp (continuous_id.sub continuous_const)).sub hψC).div_const _).continuousOn).integrableOn_compact
                (isCompact_closedBall p₀ (2 * R))
            have hJ2 : IntegrableOn (fun p => G p * fderiv ℝ ψ p e) B2 :=
              ((hGCont.mono hClos2).mul hψeC.continuousOn).integrableOn_compact (isCompact_closedBall p₀ (2 * R))
            rw [← integral_add hJ1 hJ2, ← Real.norm_eq_abs]
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
            have hLe := setIntegral_mono_on (hJ1.add hJ2).norm (g := fun _ => BG * (B₂ * h_seq (φ n))) (integrableOn_const (hs := MeasureTheory.measure_closedBall_lt_top.ne))
              measurableSet_closedBall fun p hp => by
                dsimp only [Pi.add_apply]; rw [← mul_add, Real.norm_eq_abs, abs_mul]
                have hT := hTaylor (h_seq (φ n)) (hhPos _).ne' p
                rw [abs_of_pos (hhPos _)] at hT
                exact mul_le_mul ((hMG ⟨p, hp, rfl⟩).trans (le_max_left _ _)) hT (abs_nonneg _) hBGNN
            rw [setIntegral_const, smul_eq_mul] at hLe
            have hVol2 : 0 ≤ volume.real B2 := MeasureTheory.measureReal_nonneg
            have h1 : h_seq (φ n) < ε / (2 * (BG + 1) * (B₂ + 1) * (volume.real B2 + 1)) := hhnLt.trans_le (min_le_right _ _)
            have h2 : volume.real B2 * (BG * B₂) ≤ (BG + 1) * (B₂ + 1) * (volume.real B2 + 1) := by nlinarith only [hVol2, hBGNN, hB₂NN]
            have h4 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (BG + 1) * (B₂ + 1) * (volume.real B2 + 1))
            have h5 : (BG + 1) * (B₂ + 1) * (volume.real B2 + 1) * (ε / (2 * (BG + 1) * (B₂ + 1) * (volume.real B2 + 1))) = ε / 2 := by
              field_simp [(by linarith only [hBGNN] : BG + 1 ≠ 0), (by linarith only [hB₂NN] : B₂ + 1 ≠ 0),
                (by linarith only [hVol2] : volume.real B2 + 1 ≠ 0)]
            rw [h5] at h4
            have h6 : volume.real B2 * (BG * (B₂ * h_seq (φ n))) ≤ ((BG + 1) * (B₂ + 1) * (volume.real B2 + 1)) * h_seq (φ n) := by
              rw [show volume.real B2 * (BG * (B₂ * h_seq (φ n))) = (volume.real B2 * (BG * B₂)) * h_seq (φ n) by ring]
              exact mul_le_mul_of_nonneg_right h2 (hhPos _).le
            exact hLe.trans_lt (by linarith only [h6, h4, hε])
          have hEqInt := tendsto_nhds_unique hLim1 hLim2
          have hI1 : Integrable (fun p => w_lim p * ψ p) volume := by
            have hOn : IntegrableOn (fun p => w_lim p * ψ p) K := ((hwLimCont.mono hSub).mul hψC.continuousOn).integrableOn_compact hKComp
            refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
            by_cases hp : p ∈ K; · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
          have hI2 : Integrable (fun p => F_e p * ψ p) volume := by
            have hOn : IntegrableOn (fun p => F_e p * ψ p) K :=
              ((hFeCont.mono (hSub.trans (Metric.ball_subset_ball (by linarith only [hRPos])))).mul hψC.continuousOn).integrableOn_compact hKComp
            refine ((integrable_indicator_iff hKComp.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
            by_cases hp : p ∈ K; · rw [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
          have hEq : (fun p => (w_lim p - F_e p) * ψ p) = fun p => w_lim p * ψ p - F_e p * ψ p := funext fun p => by ring
          rw [hEq, integral_sub hI1 hI2, hEqInt, sub_self]
        -- Continuous difference `w_lim - F_e` with zero integral against every `ContDiffBump` vanishes pointwise!
        intro p hp
        by_contra hNe
        have hDiffPos : 0 < |w_lim p - F_e p| := abs_pos.mpr (sub_ne_zero.mpr hNe)
        have hContD : ContinuousOn (fun q => w_lim q - F_e q) (Metric.ball p₀ R) :=
          hwLimCont.sub (hFeCont.mono (Metric.ball_subset_ball (by linarith only [hRPos])))
        obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
        obtain ⟨δ₂, hδ₂, hC2⟩ := Metric.continuousWithinAt_iff.mp (hContD p hp) (|w_lim p - F_e p| / 2) (half_pos hDiffPos)
        let δ := min δ₁ δ₂ / 2
        have hδPos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
        have hδLtMin : δ < min δ₁ δ₂ := by dsimp only [δ]; linarith only [lt_min hδ₁ hδ₂]
        let χ : ContDiffBump p := ⟨δ / 2, δ, by positivity, by linarith only [hδPos]⟩
        have hχSub : tsupport χ ⊆ Metric.ball p₀ R := by
          rw [χ.tsupport_eq]
          exact (Metric.closedBall_subset_ball (show χ.rOut < min δ₁ δ₂ from hδLtMin)).trans
            (Metric.ball_subset_ball (min_le_left _ _) |>.trans hB1)
        have hInt0 := hWeakEq χ χ.contDiff χ.hasCompactSupport hχSub
        have hSign : ∀ q ∈ Metric.closedBall p δ, |w_lim p - F_e p| / 2 ≤ |(w_lim q - F_e q)| ∧
            (0 < w_lim p - F_e p → 0 < w_lim q - F_e q) ∧ (w_lim p - F_e p < 0 → w_lim q - F_e q < 0) := fun q hq => by
          have hqLt : dist q p < δ₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hq)
            (lt_of_lt_of_le hδLtMin (min_le_right _ _))
          have hClose : |(w_lim q - F_e q) - (w_lim p - F_e p)| < |w_lim p - F_e p| / 2 := by
            simpa only [Real.dist_eq] using hC2 (hB1 (lt_of_le_of_lt (Metric.mem_closedBall.mp hq)
              (lt_of_lt_of_le hδLtMin (min_le_left _ _)))) hqLt
          rw [abs_lt] at hClose
          rcases lt_or_gt_of_ne (sub_ne_zero.mpr hNe) with hNeg | hPos
          · rw [abs_of_neg hNeg] at hClose
            have hqNeg : w_lim q - F_e q < 0 := by linarith only [hClose.2, hNeg]
            rw [abs_of_neg hNeg, abs_of_neg hqNeg]
            exact ⟨by linarith only [hClose.2], fun h => absurd h (not_lt.mpr hNeg.le), fun _ => hqNeg⟩
          · rw [abs_of_pos hPos] at hClose
            have hqPos : 0 < w_lim q - F_e q := by linarith only [hClose.1, hPos]
            rw [abs_of_pos hPos, abs_of_pos hqPos]
            exact ⟨by linarith only [hClose.1], fun _ => hqPos, fun h => absurd h (not_lt.mpr hPos.le)⟩
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
          have hNot : q ∉ tsupport χ := fun h' => hq (χ.tsupport_eq ▸ h')
          rw [image_eq_zero_of_notMem_tsupport hNot, mul_zero]] at hInt0
        have hIOn : IntegrableOn (fun q => (w_lim q - F_e q) * χ q) (Metric.closedBall p δ) :=
          ((hContD.mono (by rw [← χ.tsupport_eq]; exact hχSub)).mul χ.continuous.continuousOn).integrableOn_compact
            (isCompact_closedBall p δ)
        have hBallSub : Metric.ball p (δ / 2) ⊆ Metric.closedBall p δ :=
          Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hδPos]))
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hNe) with hNeg | hPos
        · have hNegInt : (∫ q in Metric.closedBall p δ, (w_lim q - F_e q) * χ q) ≤
              -(|w_lim p - F_e p| / 2 * (4 * (δ / 2) ^ 2)) := by
            have hNegOn : ∀ q ∈ Metric.closedBall p δ, (w_lim q - F_e q) * χ q ≤ 0 := fun q hq =>
              mul_nonpos_of_nonpos_of_nonneg ((hSign q hq).2.2 hNeg).le χ.nonneg
            have hLe1 : (∫ q in Metric.closedBall p δ, (w_lim q - F_e q) * χ q) ≤
                ∫ q in Metric.ball p (δ / 2), (w_lim q - F_e q) * χ q := by
              have h1 := setIntegral_mono_set (s := Metric.ball p (δ / 2)) (t := Metric.closedBall p δ)
                hIOn.neg (Eventually.of_forall fun q => by
                  dsimp only [Pi.neg_apply, Pi.zero_apply]
                  by_cases hq : q ∈ Metric.closedBall p δ; · exact neg_nonneg.mpr (hNegOn q hq)
                  · exact neg_nonneg.mpr (by rw [image_eq_zero_of_notMem_tsupport (f := χ) (fun h' => hq (χ.tsupport_eq ▸ h')), mul_zero]))
                (Eventually.of_forall hBallSub)
              simp only [Pi.neg_apply, integral_neg] at h1; linarith only [h1]
            have hLe2 : (∫ q in Metric.ball p (δ / 2), (w_lim q - F_e q) * χ q) ≤
                ∫ _q in Metric.ball p (δ / 2), -(|w_lim p - F_e p| / 2) :=
              setIntegral_mono_on (hIOn.mono_set hBallSub) (g := fun _ => -(|w_lim p - F_e p| / 2)) (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne))
                measurableSet_ball fun q hq => by
                  rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq), mul_one]
                  have hS := hSign q (hBallSub hq)
                  rw [abs_of_neg (hS.2.2 hNeg)] at hS; linarith only [hS.1]
            rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p (half_pos hδPos)] at hLe2
            linarith only [hLe1, hLe2]
          have hPosV : 0 < |w_lim p - F_e p| / 2 * (4 * (δ / 2) ^ 2) := by positivity
          linarith only [hInt0, hNegInt, hPosV]
        · have hPosInt : |w_lim p - F_e p| / 2 * (4 * (δ / 2) ^ 2) ≤
              ∫ q in Metric.closedBall p δ, (w_lim q - F_e q) * χ q := by
            have hPosOn : ∀ q ∈ Metric.closedBall p δ, 0 ≤ (w_lim q - F_e q) * χ q := fun q hq =>
              mul_nonneg ((hSign q hq).2.1 hPos).le χ.nonneg
            have hLe1 : (∫ q in Metric.ball p (δ / 2), (w_lim q - F_e q) * χ q) ≤
                ∫ q in Metric.closedBall p δ, (w_lim q - F_e q) * χ q :=
              setIntegral_mono_set (s := Metric.ball p (δ / 2)) (t := Metric.closedBall p δ)
                hIOn (Eventually.of_forall fun q => by
                  dsimp only [Pi.zero_apply]
                  by_cases hq : q ∈ Metric.closedBall p δ; · exact hPosOn q hq
                  · rw [image_eq_zero_of_notMem_tsupport (f := χ) (fun h' => hq (χ.tsupport_eq ▸ h')), mul_zero])
                (Eventually.of_forall hBallSub)
            have hLe2 : (∫ _q in Metric.ball p (δ / 2), |w_lim p - F_e p| / 2) ≤
                ∫ q in Metric.ball p (δ / 2), (w_lim q - F_e q) * χ q :=
              setIntegral_mono_on (f := fun _ => |w_lim p - F_e p| / 2) (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne)) (hIOn.mono_set hBallSub)
                measurableSet_ball fun q hq => by
                  rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq), mul_one]
                  have hS := hSign q (hBallSub hq)
                  rw [abs_of_pos (hS.2.1 hPos)] at hS; exact hS.1
            rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p (half_pos hδPos)] at hLe2
            linarith only [hLe1, hLe2]
          have hPosV : 0 < |w_lim p - F_e p| / 2 * (4 * (δ / 2) ^ 2) := by positivity
          linarith only [hInt0, hPosInt, hPosV]
      -- Pass `n → ∞` in the weak derivative identities for `w_h (φ n)` → `g_et, g_ey` are weak partials of `F_e` on `ball p₀ R`!
      have hWeakLim {d : ℝ × ℝ} (hd : d = (1, 0) ∨ d = (0, 1))
          {g_d : ℝ × ℝ → ℝ} (hgdCont : ContinuousOn g_d (Metric.ball p₀ R))
          (hgdUnif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ Metric.ball p₀ R, |fderiv ℝ (w_h (φ n)) p d - g_d p| ≤ ε)
          (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hSupp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Metric.ball p₀ R) :
          (∫ p : ℝ × ℝ, g_d p * ψ p) = -(∫ p : ℝ × ℝ, F_e p * fderiv ℝ ψ p d) := by
        let K := tsupport ψ
        have hKComp : IsCompact K := hSupp.isCompact
        have hψC : Continuous ψ := hψ.continuous
        have hψdC : Continuous (fun p => fderiv ℝ ψ p d) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
        obtain ⟨Mψ, hMψ⟩ := (hKComp.image hψC.norm).bddAbove
        obtain ⟨Mψd, hMψd⟩ := (hKComp.image hψdC.norm).bddAbove
        -- Exact integration by parts for each `C¹` `w_h (φ n)` on `ball p₀ R` (from `hPDEw.weak_dt`/`weak_dy` + `schauder` a.e. identification!):
        have hEqN (n : ℕ) : (∫ p : ℝ × ℝ, fderiv ℝ (w_h (φ n)) p d * ψ p) = -(∫ p : ℝ × ℝ, w_h (φ n) p * fderiv ℝ ψ p d) := by
          -- Directly by Fubini + 1D FTC on `ball p₀ (1.5 * R)` since `w_h (φ n)` is `C¹` on `ball p₀ (1.5 * R)`!
          -- Even shorter: use `hPDEw.weak_dt`/`hPDEw.weak_dy` + a.e. equality `wt_h =ᵐ fderiv (w_h) · (1, 0)` from `schauder_interior_holder_of_weakDivElliptic`!
          -- Wait: we ALREADY proved `w_h (φ n)` is `ContDiffOn ℝ 1` on `ball p₀ (1.5 * R)`, and `tsupport ψ ⊆ ball p₀ R`!
          -- Let's use `integral_fderiv_mul_eq_neg` via 1D FTC along the `d`-axis + Fubini in 15 lines!
          rcases hd with rfl | rfl
          · -- `d = (1, 0)`: `∫_{y ∈ Ioo (p₀.2 - R) (p₀.2 + R)} ∫_{x ∈ Ioo (p₀.1 - R) (p₀.1 + R)} ∂_t(w_h * ψ) = 0`!
            have hBoxEq : Metric.ball p₀ R = Ioo (p₀.1 - R) (p₀.1 + R) ×ˢ Ioo (p₀.2 - R) (p₀.2 + R) := by
              ext ⟨x, y⟩; simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, Set.mem_prod, Set.mem_Ioo]
              constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
            have hKSubBox : K ⊆ Ioo (p₀.1 - R) (p₀.1 + R) ×ˢ Ioo (p₀.2 - R) (p₀.2 + R) := hBoxEq ▸ hSub
            have hContW : ContinuousOn (w_h (φ n)) (Metric.closedBall p₀ R) :=
              (hSchauderN (φ n)).2.1.continuousOn.mono (Metric.closedBall_subset_ball (by linarith only [hRPos]))
            have hContWt : ContinuousOn (fun p => fderiv ℝ (w_h (φ n)) p (1, 0)) (Metric.closedBall p₀ R) :=
              (((hSchauderN (φ n)).2.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono
                (Metric.closedBall_subset_ball (by linarith only [hRPos]))).clm_apply continuousOn_const
            have hSupp1 : ∀ p ∉ Metric.ball p₀ R, fderiv ℝ (w_h (φ n)) p (1, 0) * ψ p = 0 := fun p hp => by
              rw [image_eq_zero_of_notMem_tsupport fun h' => hp (hSub h'), mul_zero]
            have hSupp2 : ∀ p ∉ Metric.ball p₀ R, w_h (φ n) p * fderiv ℝ ψ p (1, 0) = 0 := fun p hp => by
              have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (hSub (tsupport_fderiv_subset ℝ h'))
              simp [h0]
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp2]
            have hI1 : IntegrableOn (fun p => fderiv ℝ (w_h (φ n)) p (1, 0) * ψ p) (Metric.ball p₀ R) :=
              ((hContWt.mul hψC.continuousOn).integrableOn_compact (isCompact_closedBall p₀ R)).mono_set Metric.ball_subset_closedBall
            have hI2 : IntegrableOn (fun p => w_h (φ n) p * fderiv ℝ ψ p (1, 0)) (Metric.ball p₀ R) :=
              ((hContW.mul hψdC.continuousOn).integrableOn_compact (isCompact_closedBall p₀ R)).mono_set Metric.ball_subset_closedBall
            have hSum0 : (∫ p in Metric.ball p₀ R, (fderiv ℝ (w_h (φ n)) p (1, 0) * ψ p + w_h (φ n) p * fderiv ℝ ψ p (1, 0))) = 0 := by
              have hIAdd : Integrable (fun p => fderiv ℝ (w_h (φ n)) p (1, 0) * ψ p + w_h (φ n) p * fderiv ℝ ψ p (1, 0))
                  ((volume.restrict (Ioo (p₀.1 - R) (p₀.1 + R))).prod (volume.restrict (Ioo (p₀.2 - R) (p₀.2 + R)))) := by
                rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hBoxEq]; exact hI1.add hI2
              rw [hBoxEq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hIAdd]
              refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
              rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith only [hRPos])]
              have hD (x : ℝ) (hx : x ∈ Set.uIcc (p₀.1 - R) (p₀.1 + R)) :
                  HasDerivAt (fun t => w_h (φ n) (t, y) * ψ (t, y))
                    (fderiv ℝ (w_h (φ n)) (x, y) (1, 0) * ψ (x, y) + w_h (φ n) (x, y) * fderiv ℝ ψ (x, y) (1, 0)) x := by
                rw [Set.uIcc_of_le (by linarith only [hRPos])] at hx
                have hMem : (x, y) ∈ Metric.ball p₀ (1.5 * R) := by
                  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
                  exact ⟨⟨by linarith only [hx.1, hRPos], by linarith only [hx.2, hRPos]⟩,
                         ⟨by linarith only [hy.1, hRPos], by linarith only [hy.2, hRPos]⟩⟩
                have hProdX : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x := by
                  exact (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
                have hd1 := (((hSchauderN (φ n)).2.1.contDiffAt (Metric.isOpen_ball.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hProdX
                have hd2 := ((hψ.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt x hProdX
                exact hd1.mul hd2
              have hIntLine : IntervalIntegrable (fun x => fderiv ℝ (w_h (φ n)) (x, y) (1, 0) * ψ (x, y) + w_h (φ n) (x, y) * fderiv ℝ ψ (x, y) (1, 0))
                  volume (p₀.1 - R) (p₀.1 + R) :=
                ContinuousOn.intervalIntegrable (by
                  rw [Set.uIcc_of_le (by linarith only [hRPos])]
                  have hSubL : ∀ x ∈ Icc (p₀.1 - R) (p₀.1 + R), (x, y) ∈ Metric.closedBall p₀ R := fun x hx => by
                    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
                    exact ⟨⟨by linarith only [hx.1], by linarith only [hx.2]⟩, ⟨by linarith only [hy.1], by linarith only [hy.2]⟩⟩
                  exact ((hContWt.comp (continuous_id.prodMk continuous_const).continuousOn hSubL).mul
                    (hψC.comp (continuous_id.prodMk continuous_const)).continuousOn).add
                    ((hContW.comp (continuous_id.prodMk continuous_const).continuousOn hSubL).mul
                    (hψdC.comp (continuous_id.prodMk continuous_const)).continuousOn))
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hIntLine]
              have h0R : ψ (p₀.1 + R, y) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
                have := (hKSubBox h').1.2; linarith only [this]
              have h0L : ψ (p₀.1 - R, y) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
                have := (hKSubBox h').1.1; linarith only [this]
              simp [h0R, h0L]
            rw [integral_add hI1 hI2] at hSum0; linarith only [hSum0]
          · -- `d = (0, 1)`: symmetric Fubini + 1D FTC along the `y`-axis!
            have hBoxEq : Metric.ball p₀ R = Ioo (p₀.1 - R) (p₀.1 + R) ×ˢ Ioo (p₀.2 - R) (p₀.2 + R) := by
              ext ⟨x, y⟩; simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, Set.mem_prod, Set.mem_Ioo]
              constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
            have hKSubBox : K ⊆ Ioo (p₀.1 - R) (p₀.1 + R) ×ˢ Ioo (p₀.2 - R) (p₀.2 + R) := hBoxEq ▸ hSub
            have hContW : ContinuousOn (w_h (φ n)) (Metric.closedBall p₀ R) :=
              (hSchauderN (φ n)).2.1.continuousOn.mono (Metric.closedBall_subset_ball (by linarith only [hRPos]))
            have hContWy : ContinuousOn (fun p => fderiv ℝ (w_h (φ n)) p (0, 1)) (Metric.closedBall p₀ R) :=
              (((hSchauderN (φ n)).2.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono
                (Metric.closedBall_subset_ball (by linarith only [hRPos]))).clm_apply continuousOn_const
            have hSupp1 : ∀ p ∉ Metric.ball p₀ R, fderiv ℝ (w_h (φ n)) p (0, 1) * ψ p = 0 := fun p hp => by
              rw [image_eq_zero_of_notMem_tsupport fun h' => hp (hSub h'), mul_zero]
            have hSupp2 : ∀ p ∉ Metric.ball p₀ R, w_h (φ n) p * fderiv ℝ ψ p (0, 1) = 0 := fun p hp => by
              have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (hSub (tsupport_fderiv_subset ℝ h'))
              simp [h0]
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp2]
            have hI1 : IntegrableOn (fun p => fderiv ℝ (w_h (φ n)) p (0, 1) * ψ p) (Metric.ball p₀ R) :=
              ((hContWy.mul hψC.continuousOn).integrableOn_compact (isCompact_closedBall p₀ R)).mono_set Metric.ball_subset_closedBall
            have hI2 : IntegrableOn (fun p => w_h (φ n) p * fderiv ℝ ψ p (0, 1)) (Metric.ball p₀ R) :=
              ((hContW.mul hψdC.continuousOn).integrableOn_compact (isCompact_closedBall p₀ R)).mono_set Metric.ball_subset_closedBall
            have hSum0 : (∫ p in Metric.ball p₀ R, (fderiv ℝ (w_h (φ n)) p (0, 1) * ψ p + w_h (φ n) p * fderiv ℝ ψ p (0, 1))) = 0 := by
              have hIAdd : Integrable (fun p => fderiv ℝ (w_h (φ n)) p (0, 1) * ψ p + w_h (φ n) p * fderiv ℝ ψ p (0, 1))
                  ((volume.restrict (Ioo (p₀.1 - R) (p₀.1 + R))).prod (volume.restrict (Ioo (p₀.2 - R) (p₀.2 + R)))) := by
                rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hBoxEq]; exact hI1.add hI2
              rw [hBoxEq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hIAdd]
              refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
              rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith only [hRPos])]
              have hD (y : ℝ) (hy : y ∈ Set.uIcc (p₀.2 - R) (p₀.2 + R)) :
                  HasDerivAt (fun s => w_h (φ n) (x, s) * ψ (x, s))
                    (fderiv ℝ (w_h (φ n)) (x, y) (0, 1) * ψ (x, y) + w_h (φ n) (x, y) * fderiv ℝ ψ (x, y) (0, 1)) y := by
                rw [Set.uIcc_of_le (by linarith only [hRPos])] at hy
                have hMem : (x, y) ∈ Metric.ball p₀ (1.5 * R) := by
                  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
                  exact ⟨⟨by linarith only [hx.1, hRPos], by linarith only [hx.2, hRPos]⟩,
                         ⟨by linarith only [hy.1, hRPos], by linarith only [hy.2, hRPos]⟩⟩
                have hProdY : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y := by
                  exact (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
                have hd1 := (((hSchauderN (φ n)).2.1.contDiffAt (Metric.isOpen_ball.mem_nhds hMem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y hProdY
                have hd2 := ((hψ.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt y hProdY
                exact hd1.mul hd2
              have hIntLine : IntervalIntegrable (fun y => fderiv ℝ (w_h (φ n)) (x, y) (0, 1) * ψ (x, y) + w_h (φ n) (x, y) * fderiv ℝ ψ (x, y) (0, 1))
                  volume (p₀.2 - R) (p₀.2 + R) :=
                ContinuousOn.intervalIntegrable (by
                  rw [Set.uIcc_of_le (by linarith only [hRPos])]
                  have hSubL : ∀ y ∈ Icc (p₀.2 - R) (p₀.2 + R), (x, y) ∈ Metric.closedBall p₀ R := fun y hy => by
                    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
                    exact ⟨⟨by linarith only [hx.1], by linarith only [hx.2]⟩, ⟨by linarith only [hy.1], by linarith only [hy.2]⟩⟩
                  exact ((hContWy.comp (continuous_const.prodMk continuous_id).continuousOn hSubL).mul
                    (hψC.comp (continuous_const.prodMk continuous_id)).continuousOn).add
                    ((hContW.comp (continuous_const.prodMk continuous_id).continuousOn hSubL).mul
                    (hψdC.comp (continuous_const.prodMk continuous_id)).continuousOn))
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hIntLine]
              have h0T : ψ (x, p₀.2 + R) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
                have := (hKSubBox h').2.2; linarith only [this]
              have h0B : ψ (x, p₀.2 - R) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
                have := (hKSubBox h').2.1; linarith only [this]
              simp [h0T, h0B]
            rw [integral_add hI1 hI2] at hSum0; linarith only [hSum0]
        -- Pass `n → ∞` on both sides of `hEqN n`!
        have hLimL : Tendsto (fun n => ∫ p : ℝ × ℝ, fderiv ℝ (w_h (φ n)) p d * ψ p) atTop (𝓝 (∫ p : ℝ × ℝ, g_d p * ψ p)) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          let Bψ := max Mψ 0 + 1
          have hBψPos : 0 < Bψ := by dsimp only [Bψ]; linarith only [le_max_right Mψ 0]
          obtain ⟨N, hN⟩ := hgdUnif (ε / (2 * Bψ * (volume.real K + 1))) (by positivity)
          refine ⟨N, fun n hn => ?_⟩
          have hOut {f : ℝ × ℝ → ℝ} : (∫ p : ℝ × ℝ, f p * ψ p) = ∫ p in K, f p * ψ p :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun p hp => by
              rw [image_eq_zero_of_notMem_tsupport (f := ψ) hp, mul_zero]).symm
          rw [Real.dist_eq, hOut, hOut]
          have hContD : ContinuousOn (fun p => fderiv ℝ (w_h (φ n)) p d) K :=
            (((hSchauderN (φ n)).2.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono
              (hSub.trans (Metric.ball_subset_ball (by linarith only [hRPos])))).clm_apply continuousOn_const
          have hI1 : IntegrableOn (fun p => fderiv ℝ (w_h (φ n)) p d * ψ p) K := (hContD.mul hψC.continuousOn).integrableOn_compact hKComp
          have hI2 : IntegrableOn (fun p => g_d p * ψ p) K := ((hgdCont.mono hSub).mul hψC.continuousOn).integrableOn_compact hKComp
          rw [← integral_sub hI1 hI2, ← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
          have hLe := setIntegral_mono_on (hI1.sub hI2).norm (g := fun _ => ε / (2 * Bψ * (volume.real K + 1)) * Bψ) (integrableOn_const (hs := hKComp.measure_lt_top.ne)) hKComp.measurableSet fun p hp => by
            dsimp only [Pi.sub_apply]; rw [← sub_mul, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hN n hn p (hSub hp)) ((hMψ ⟨p, hp, rfl⟩).trans (by dsimp only [Bψ]; linarith only [le_max_left Mψ 0])) (abs_nonneg _) (by positivity)
          rw [setIntegral_const, smul_eq_mul] at hLe
          have hVolK : 0 ≤ volume.real K := MeasureTheory.measureReal_nonneg
          have hS : volume.real K * (ε / (2 * Bψ * (volume.real K + 1)) * Bψ) = (ε / 2) * (volume.real K / (volume.real K + 1)) := by
            field_simp [hBψPos.ne', (by linarith only [hVolK] : volume.real K + 1 ≠ 0)]
          have hLt : volume.real K * (ε / (2 * Bψ * (volume.real K + 1)) * Bψ) < ε := by
            rw [hS]; nlinarith only [(div_le_one (by linarith only [hVolK])).mpr (by linarith : volume.real K ≤ volume.real K + 1), hε]
          exact hLe.trans_lt hLt
        have hLimR : Tendsto (fun n => -(∫ p : ℝ × ℝ, w_h (φ n) p * fderiv ℝ ψ p d)) atTop (𝓝 (-(∫ p : ℝ × ℝ, F_e p * fderiv ℝ ψ p d))) := by
          refine Tendsto.neg ?_
          rw [Metric.tendsto_atTop]; intro ε hε
          let Bψ := max Mψd 0 + 1
          have hBψPos : 0 < Bψ := by dsimp only [Bψ]; linarith only [le_max_right Mψd 0]
          obtain ⟨N, hN⟩ := hwLimUnif (ε / (2 * Bψ * (volume.real K + 1))) (by positivity)
          refine ⟨N, fun n hn => ?_⟩
          have hOut {f : ℝ × ℝ → ℝ} : (∫ p : ℝ × ℝ, f p * fderiv ℝ ψ p d) = ∫ p in K, f p * fderiv ℝ ψ p d :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun p hp => by
              have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (tsupport_fderiv_subset ℝ h')
              simp [h0]).symm
          rw [Real.dist_eq, hOut, hOut]
          have hI1 : IntegrableOn (fun p => w_h (φ n) p * fderiv ℝ ψ p d) K :=
            ((((hSchauderN (φ n)).2.1.continuousOn.mono (hSub.trans (Metric.ball_subset_ball (by linarith only [hRPos])))).mul hψdC.continuousOn).integrableOn_compact hKComp)
          have hI2 : IntegrableOn (fun p => F_e p * fderiv ℝ ψ p d) K :=
            ((hFeCont.mono (hSub.trans (Metric.ball_subset_ball (by linarith only [hRPos])))).mul hψdC.continuousOn).integrableOn_compact hKComp
          rw [← integral_sub hI1 hI2, ← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
          have hLe := setIntegral_mono_on (hI1.sub hI2).norm (g := fun _ => ε / (2 * Bψ * (volume.real K + 1)) * Bψ) (integrableOn_const (hs := hKComp.measure_lt_top.ne)) hKComp.measurableSet fun p hp => by
            dsimp only [Pi.sub_apply]; rw [← sub_mul, Real.norm_eq_abs, abs_mul, ← hwLimEqFe p (hSub hp)]
            have hIdx : N ≤ φ₁ (φ₂ n) := hn.trans ((hφ₂Mono.id_le n).trans (hφ₁Mono.id_le (φ₂ n)))
            exact mul_le_mul (hN (φ₁ (φ₂ n)) hIdx p (hSub hp))
              ((hMψd ⟨p, hp, rfl⟩).trans (by dsimp only [Bψ]; linarith only [le_max_left Mψd 0])) (abs_nonneg _) (by positivity)
          rw [setIntegral_const, smul_eq_mul] at hLe
          have hVolK : 0 ≤ volume.real K := MeasureTheory.measureReal_nonneg
          have hS : volume.real K * (ε / (2 * Bψ * (volume.real K + 1)) * Bψ) = (ε / 2) * (volume.real K / (volume.real K + 1)) := by
            field_simp [hBψPos.ne', (by linarith only [hVolK] : volume.real K + 1 ≠ 0)]
          have hLt : volume.real K * (ε / (2 * Bψ * (volume.real K + 1)) * Bψ) < ε := by
            rw [hS]; nlinarith only [(div_le_one (by linarith only [hVolK])).mpr (by linarith : volume.real K ≤ volume.real K + 1), hε]
          exact hLe.trans_lt hLt
        exact tendsto_nhds_unique hLimL (hLimR.congr fun n => (hEqN n).symm)
      -- Upgrade `F_e` to `ContDiffOn ℝ 1 F_e (ball p₀ R)` via `contDiffOn_one_of_weak_continuous_partials`!
      refine (contDiffOn_one_of_weak_continuous_partials Metric.isOpen_ball
        (hFeCont.mono (Metric.ball_subset_ball (by linarith only [hRPos]))) hgetCont hgeyCont
        (hWeakLim (Or.inl rfl) hgetCont fun ε hε => by
          obtain ⟨N, hN⟩ := hgetUnif ε hε
          exact ⟨N, fun n hn p hp => hN (φ₂ n) (hn.trans (hφ₂Mono.id_le n)) p hp⟩)
        (hWeakLim (Or.inr rfl) hgeyCont hgeyUnif)).1

set_option maxHeartbeats 600000 in
/-- **Main Weak-to-Classical Theorem (`weakEL_to_classical_inverseHeight`)**:
If `G` is continuous on an open set `Ω ⊆ ℝ × ℝ` with weak `L²_loc` partials `(v, g_y)`, uniform
ellipticity `c_lo ≤ -g_y ≤ c_hi` a.e. on `Ω`, and satisfies the weak nonlinear inverse-height
Euler–Lagrange equation `∫_Ω (v φ_t + inverseHeightFlux (g_y) φ_y) = 0`, then `G` is classically
`C²` on `Ω` (`ContDiffOn ℝ 2 G Ω`) and satisfies `SatisfiesInverseHeightEquation G p` and
`c_lo ≤ -inverseHeightPartialY G p ≤ c_hi` at EVERY `p ∈ Ω`. -/
theorem weakEL_to_classical_inverseHeight {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {c_lo c_hi : ℝ} (hclo : 0 < c_lo) (hchi : c_lo ≤ c_hi)
    {G v g_y : ℝ × ℝ → ℝ}
    (hGCont : ContinuousOn G Ω)
    (hvLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp v 2 (volume.restrict K))
    (hgyLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g_y 2 (volume.restrict K))
    (hgyBnd : ∀ᵐ p ∂volume.restrict Ω, c_lo ≤ -g_y p ∧ -g_y p ≤ c_hi)
    (hWeakDt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, v p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (1, 0)))
    (hWeakDy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, G p * fderiv ℝ ψ p (0, 1)))
    (hWeakEL : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p : ℝ × ℝ, (v p * fderiv ℝ φ p (1, 0) + inverseHeightFlux (g_y p) * fderiv ℝ φ p (0, 1))) = 0) :
    ContDiffOn ℝ 2 G Ω ∧
    (∀ p ∈ Ω, SatisfiesInverseHeightEquation G p) ∧
    (∀ p ∈ Ω, c_lo ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ c_hi) := by
  have hLocal (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ Ω) :
      ∃ r > 0, Metric.ball p₀ r ⊆ Ω ∧
        ContDiffOn ℝ 2 G (Metric.ball p₀ r) ∧
        (∀ p ∈ Metric.ball p₀ r, SatisfiesInverseHeightEquation G p) ∧
        (∀ p ∈ Metric.ball p₀ r, c_lo ≤ -inverseHeightPartialY G p ∧ -inverseHeightPartialY G p ≤ c_hi) := by
    obtain ⟨R_0, hR0Pos, hR0Sub⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
    let R : ℝ := R_0 / 16
    have hRPos : 0 < R := by dsimp only [R]; positivity
    have hClos8 : Metric.closedBall p₀ (8 * R) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by dsimp only [R]; linarith only [hR0Pos])).trans hR0Sub
    obtain ⟨hαPos, hαLe, F_t, H_t, _, hFtCont, hFtBd, _, hFtWeak⟩ :=
      weakEL_pass1_dir hΩ hclo hchi hRPos hClos8 hGCont hvLp hgyLp hgyBnd hWeakDt hWeakDy hWeakEL (1, 0) (Or.inl rfl)
    obtain ⟨_, _, F_y, H_y, hHyNN, hFyCont, hFyBd, hFyHold, hFyWeak⟩ :=
      weakEL_pass1_dir hΩ hclo hchi hRPos hClos8 hGCont hvLp hgyLp hgyBnd hWeakDt hWeakDy hWeakEL (0, 1) (Or.inr rfl)
    have hB35SubΩ : Metric.ball p₀ (3.5 * R) ⊆ Ω :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hRPos]))).trans hClos8
    have hAEEqOfWeak {f g : ℝ × ℝ → ℝ} (hfLp : MemLp f 2 (volume.restrict (Metric.ball p₀ (3.5 * R))))
        (hgLp : MemLp g 2 (volume.restrict (Metric.ball p₀ (3.5 * R))))
        (hZero : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Metric.ball p₀ (3.5 * R) → (∫ p : ℝ × ℝ, (f p - g p) * ψ p) = 0) :
        f =ᵐ[volume.restrict (Metric.ball p₀ (3.5 * R))] g := by
      have hOnSub (r : ℝ) (hr : 0 < r) (hrLt : r < 3.5 * R) :
          f =ᵐ[volume.restrict (Metric.ball p₀ r)] g := by
        let B35 := Metric.ball p₀ (3.5 * R)
        let d₀ := B35.indicator (fun p => f p - g p)
        have hd₀Lp : MemLp d₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hfLp.sub hgLp)
        let δ := (3.5 * R - r) / 2
        have hδPos : 0 < δ := half_pos (sub_pos.mpr hrLt)
        let φ_k (k : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
          ⟨δ / (4 * ((k + 2 : ℕ) : ℝ)), δ / (2 * ((k + 2 : ℕ) : ℝ)), by positivity,
            by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hδPos, (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]⟩
        have hφkTend0 : Tendsto (fun k => (φ_k k).rOut) atTop (𝓝 0) := by
          change Tendsto (fun k : ℕ => δ / (2 * ((k + 2 : ℕ) : ℝ))) atTop (𝓝 0)
          have hEq : (fun k : ℕ => δ / (2 * ((k + 2 : ℕ) : ℝ))) = fun k : ℕ => (δ / 2) / ((k + 2 : ℕ) : ℝ) := funext fun k => by ring
          rw [hEq]; exact (tendsto_const_div_atTop_nhds_zero_nat (δ / 2)).comp (tendsto_add_atTop_nat 2)
        have hMoll0 (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ Metric.ball p₀ r) : prodMollify (φ_k k) d₀ q = 0 := by
          let ρ := (φ_k k).normed volume
          let ψ (ζ : ℝ × ℝ) : ℝ := ρ (q - ζ)
          have hψCD : ContDiff ℝ (⊤ : ℕ∞) ψ := (φ_k k).contDiff_normed.comp (contDiff_const.sub contDiff_id)
          have hψSub : tsupport ψ ⊆ B35 := by
            have hOut : (φ_k k).rOut < δ := by
              change δ / (2 * ((k + 2 : ℕ) : ℝ)) < δ
              have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
              exact div_lt_self hδPos (by linarith only [h2])
            dsimp only [B35]
            have hRadLt : r + (φ_k k).rOut < 3.5 * R := by dsimp only [δ] at hOut; linarith only [hOut, hrLt]
            refine (closure_minimal (t := Metric.closedBall p₀ (r + (φ_k k).rOut)) (fun ζ hζ => ?_) Metric.isClosed_closedBall).trans
              (Metric.closedBall_subset_ball hRadLt)
            rw [Metric.mem_closedBall]
            have hMem : q - ζ ∈ tsupport ρ := subset_tsupport ρ hζ
            rw [(φ_k k).tsupport_normed_eq (μ := volume), Metric.mem_closedBall, dist_zero_right] at hMem
            have hqB := Metric.mem_ball.mp hq
            calc dist ζ p₀ ≤ dist ζ q + dist q p₀ := dist_triangle _ _ _
              _ ≤ (φ_k k).rOut + r := add_le_add (by rwa [dist_comm, dist_eq_norm]) hqB.le
              _ = r + (φ_k k).rOut := add_comm _ _
          have hψComp : HasCompactSupport ψ := (isCompact_closedBall p₀ (3.5 * R)).of_isClosed_subset (isClosed_tsupport _) (hψSub.trans Metric.ball_subset_closedBall)
          have hEq : prodMollify (φ_k k) d₀ q = ∫ ζ : ℝ × ℝ, (f ζ - g ζ) * ψ ζ := by
            unfold prodMollify MeasureTheory.convolution
            simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
            rw [← MeasureTheory.integral_sub_left_eq_self (fun t => ρ t * d₀ (q - t)) volume q]
            refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
            simp only [sub_sub_cancel]
            by_cases hζ : ζ ∈ B35
            · dsimp only [d₀, ψ]; rw [Set.indicator_of_mem hζ, mul_comm]
            · have h0 : ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h' => hζ (hψSub h')
              dsimp only [d₀]; rw [Set.indicator_of_notMem hζ, h0, mul_zero, mul_zero]
          rw [hEq]; exact hZero ψ hψCD hψComp hψSub
        have hSq0 : (∫ q in Metric.ball p₀ r, (f q - g q) ^ 2) = 0 := by
          have hLim0 := prodMollify_L2_tendsto hφkTend0 hd₀Lp
          have hLe (k : ℕ) : (∫ q in Metric.ball p₀ r, (f q - g q) ^ 2) ≤
              ∫ q : ℝ × ℝ, (prodMollify (φ_k k) d₀ q - d₀ q) ^ 2 := by
            have hEq : (∫ q in Metric.ball p₀ r, (f q - g q) ^ 2) =
                ∫ q in Metric.ball p₀ r, (prodMollify (φ_k k) d₀ q - d₀ q) ^ 2 :=
              setIntegral_congr_fun measurableSet_ball fun q hq => by
                rw [hMoll0 k q hq, zero_sub, neg_sq]; dsimp only [d₀]; rw [Set.indicator_of_mem (Metric.ball_subset_ball hrLt.le hq)]
            rw [hEq]
            exact setIntegral_le_integral (((prodMollify_L2_contraction (φ_k k) hd₀Lp).1.sub hd₀Lp).integrable_sq)
              (Eventually.of_forall fun _ => sq_nonneg _)
          exact le_antisymm (ge_of_tendsto hLim0 (Eventually.of_forall hLe))
            (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
        have hIntSq : IntegrableOn (fun q => (f q - g q) ^ 2) (Metric.ball p₀ r) :=
          ((hfLp.sub hgLp).integrable_sq).mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hrLt.le) le_rfl)
        have hAE0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hIntSq).mp hSq0
        filter_upwards [hAE0] with q hq
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hq)
      have hUnion : Metric.ball p₀ (3.5 * R) = ⋃ n : ℕ, Metric.ball p₀ (3.5 * R * (1 - 1 / ((n + 2 : ℕ) : ℝ))) := by
        ext q; simp only [Set.mem_iUnion, Metric.mem_ball]
        constructor
        · intro hq
          obtain ⟨n, hn⟩ := exists_nat_gt (3.5 * R / (3.5 * R - dist q p₀))
          refine ⟨n, ?_⟩
          have h1 : 3.5 * R / ((n + 2 : ℕ) : ℝ) < 3.5 * R - dist q p₀ := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 : 3.5 * R < (n : ℝ) * (3.5 * R - dist q p₀) := (div_lt_iff₀ (sub_pos.mpr hq)).mp hn
            have h3 : (n : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n < n + 2)
            nlinarith only [h2, h3, sub_pos.mpr hq]
          linarith only [h1, show 3.5 * R * (1 - 1 / ((n + 2 : ℕ) : ℝ)) = 3.5 * R - 3.5 * R / ((n + 2 : ℕ) : ℝ) by ring]
        · rintro ⟨n, hn⟩
          have hPos : 0 < 3.5 * R / ((n + 2 : ℕ) : ℝ) := by positivity
          linarith only [hn, hPos, show 3.5 * R * (1 - 1 / ((n + 2 : ℕ) : ℝ)) = 3.5 * R - 3.5 * R / ((n + 2 : ℕ) : ℝ) by ring]
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_ball, hUnion, Set.inter_iUnion]
      refine measure_iUnion_null fun n => ?_
      have hSub := hOnSub (3.5 * R * (1 - 1 / ((n + 2 : ℕ) : ℝ))) (by
        have h1 : 1 / ((n + 2 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n + 2))
        nlinarith only [h1, hRPos]) (by
        have h1 : 0 < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
        nlinarith only [h1, hRPos])
      rwa [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_ball] at hSub
    have hFtLp35 : MemLp F_t 2 (volume.restrict (Metric.ball p₀ (3.5 * R))) := by
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball p₀ (3.5 * R))) := ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
      refine MemLp.of_bound (hFtCont.aestronglyMeasurable measurableSet_ball) H_t ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp; exact hFtBd p hp
    have hFyLp35 : MemLp F_y 2 (volume.restrict (Metric.ball p₀ (3.5 * R))) := by
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball p₀ (3.5 * R))) := ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
      refine MemLp.of_bound (hFyCont.aestronglyMeasurable measurableSet_ball) H_y ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp; exact hFyBd p hp
    have hvLp35 : MemLp v 2 (volume.restrict (Metric.ball p₀ (3.5 * R))) :=
      (hvLp _ (isCompact_closedBall p₀ (8 * R)) hClos8).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hRPos]))) le_rfl)
    have hgyLp35 : MemLp g_y 2 (volume.restrict (Metric.ball p₀ (3.5 * R))) :=
      (hgyLp _ (isCompact_closedBall p₀ (8 * R)) hClos8).mono_measure
        (Measure.restrict_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hRPos]))) le_rfl)
    have hIntMul {f ψ : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Metric.ball p₀ (3.5 * R))))
        (hψC : Continuous ψ) (hSupp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Metric.ball p₀ (3.5 * R)) :
        Integrable (fun p => f p * ψ p) volume := by
      haveI : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by rw [Measure.restrict_apply_univ]; exact hSupp.isCompact.measure_lt_top⟩
      obtain ⟨M, hM⟩ := (hSupp.isCompact.image hψC.norm).bddAbove
      have hOn : IntegrableOn (fun p => f p * ψ p) (tsupport ψ) :=
        (((hf.mono_measure (Measure.restrict_mono hSub le_rfl)).integrable one_le_two).norm.const_mul (max M 0)).mono'
          (((hf.mono_measure (Measure.restrict_mono hSub le_rfl)).aestronglyMeasurable).mul (hψC.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
          (by filter_upwards [ae_restrict_mem hSupp.isCompact.measurableSet] with p hp
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))
      refine ((integrable_indicator_iff hSupp.isCompact.measurableSet).mpr hOn).congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ tsupport ψ; · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    have hFtAEv : F_t =ᵐ[volume.restrict (Metric.ball p₀ (3.5 * R))] v :=
      hAEEqOfWeak hFtLp35 hvLp35 fun ψ hψ hSupp hSub => by
        have hEq : (fun p => (F_t p - v p) * ψ p) = fun p => F_t p * ψ p - v p * ψ p := funext fun p => by ring
        rw [hEq, integral_sub (hIntMul hFtLp35 hψ.continuous hSupp hSub) (hIntMul hvLp35 hψ.continuous hSupp hSub),
          hFtWeak ψ hψ hSupp hSub, hWeakDt ψ hψ hSupp (hSub.trans hB35SubΩ), sub_self]
    have hFyAEgy : F_y =ᵐ[volume.restrict (Metric.ball p₀ (3.5 * R))] g_y :=
      hAEEqOfWeak hFyLp35 hgyLp35 fun ψ hψ hSupp hSub => by
        have hEq : (fun p => (F_y p - g_y p) * ψ p) = fun p => F_y p * ψ p - g_y p * ψ p := funext fun p => by ring
        rw [hEq, integral_sub (hIntMul hFyLp35 hψ.continuous hSupp hSub) (hIntMul hgyLp35 hψ.continuous hSupp hSub),
          hFyWeak ψ hψ hSupp hSub, hWeakDy ψ hψ hSupp (hSub.trans hB35SubΩ), sub_self]
    have hFyBndPt (p : ℝ × ℝ) (hp : p ∈ Metric.ball p₀ (3.5 * R)) : c_lo ≤ -F_y p ∧ -F_y p ≤ c_hi := by
      have hAE : ∀ᵐ q ∂volume.restrict (Metric.ball p₀ (3.5 * R)), c_lo ≤ -F_y q ∧ -F_y q ≤ c_hi := by
        filter_upwards [hFyAEgy, ae_restrict_of_ae_restrict_of_subset hB35SubΩ hgyBnd] with q hq1 hq2
        rwa [hq1]
      constructor <;> by_contra hBad
      · push_neg at hBad
        obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
        obtain ⟨δ₂, hδ₂, hC2⟩ := Metric.continuousWithinAt_iff.mp (hFyCont p hp) ((c_lo - (-F_y p)) / 2) (half_pos (sub_pos.mpr hBad))
        let δ := min δ₁ δ₂
        have hSub : Metric.ball p δ ⊆ {q | ¬(c_lo ≤ -F_y q ∧ -F_y q ≤ c_hi)} ∩ Metric.ball p₀ (3.5 * R) := fun q hq => by
          have hqB : q ∈ Metric.ball p₀ (3.5 * R) := hB1 (Metric.ball_subset_ball (min_le_left _ _) hq)
          have hClose : |F_y q - F_y p| < (c_lo - (-F_y p)) / 2 := by
            simpa only [Real.dist_eq] using hC2 hqB (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
          rw [abs_lt] at hClose; exact ⟨fun h => by linarith only [h.1, hClose.1, hBad], hqB⟩
        rw [ae_iff, Measure.restrict_apply' measurableSet_ball] at hAE
        have hVol0 : volume.real (Metric.ball p δ) = 0 := by rw [Measure.real, measure_mono_null hSub hAE, ENNReal.toReal_zero]
        rw [volume_real_sqBall p (lt_min hδ₁ hδ₂)] at hVol0; linarith only [hVol0, show (0 : ℝ) < 4 * δ ^ 2 by positivity]
      · push_neg at hBad
        obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p hp
        obtain ⟨δ₂, hδ₂, hC2⟩ := Metric.continuousWithinAt_iff.mp (hFyCont p hp) ((-F_y p - c_hi) / 2) (half_pos (sub_pos.mpr hBad))
        let δ := min δ₁ δ₂
        have hSub : Metric.ball p δ ⊆ {q | ¬(c_lo ≤ -F_y q ∧ -F_y q ≤ c_hi)} ∩ Metric.ball p₀ (3.5 * R) := fun q hq => by
          have hqB : q ∈ Metric.ball p₀ (3.5 * R) := hB1 (Metric.ball_subset_ball (min_le_left _ _) hq)
          have hClose : |F_y q - F_y p| < (-F_y p - c_hi) / 2 := by
            simpa only [Real.dist_eq] using hC2 hqB (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _))
          rw [abs_lt] at hClose; exact ⟨fun h => by linarith only [h.2, hClose.2, hBad], hqB⟩
        rw [ae_iff, Measure.restrict_apply' measurableSet_ball] at hAE
        have hVol0 : volume.real (Metric.ball p δ) = 0 := by rw [Measure.real, measure_mono_null hSub hAE, ENNReal.toReal_zero]
        rw [volume_real_sqBall p (lt_min hδ₁ hδ₂)] at hVol0; linarith only [hVol0, show (0 : ℝ) < 4 * δ ^ 2 by positivity]
    have hFtCD1 : ContDiffOn ℝ 1 F_t (Metric.ball p₀ R) :=
      weakEL_pass2_dir hΩ hclo hchi hRPos hClos8 hGCont hvLp hgyLp hgyBnd hWeakDt hWeakDy hWeakEL
        hαPos hαLe hHyNN hFyHold hFyAEgy hFyBndPt (1, 0) (Or.inl rfl) hFtCont hFtWeak
    have hFyCD1 : ContDiffOn ℝ 1 F_y (Metric.ball p₀ R) :=
      weakEL_pass2_dir hΩ hclo hchi hRPos hClos8 hGCont hvLp hgyLp hgyBnd hWeakDt hWeakDy hWeakEL
        hαPos hαLe hHyNN hFyHold hFyAEgy hFyBndPt (0, 1) (Or.inr rfl) hFyCont hFyWeak
    -- Upgrade `G` to `C¹(ball p₀ R)` with `HasFDerivAt G (F_t p • fst + F_y p • snd) p`, then `C²` + PDE via `satisfiesInverseHeightEquation_of_weakEL_contDiff`!
    have hB1Sub35 : Metric.ball p₀ R ⊆ Metric.ball p₀ (3.5 * R) := Metric.ball_subset_ball (by linarith only [hRPos])
    have hB1SubΩ : Metric.ball p₀ R ⊆ Ω := hB1Sub35.trans hB35SubΩ
    obtain ⟨_, hGDeriv⟩ := contDiffOn_one_of_weak_continuous_partials Metric.isOpen_ball
      (hGCont.mono hB1SubΩ) (hFtCont.mono hB1Sub35) (hFyCont.mono hB1Sub35)
      (fun ψ h1 h2 h3 => hFtWeak ψ h1 h2 (h3.trans hB1Sub35))
      (fun ψ h1 h2 h3 => hFyWeak ψ h1 h2 (h3.trans hB1Sub35))
    have hWeakEL_F : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball p₀ R →
        (∫ p : ℝ × ℝ, (F_t p * fderiv ℝ φ p (1, 0) + inverseHeightFlux (F_y p) * fderiv ℝ φ p (0, 1))) = 0 := fun φ hφ hSupp hSub => by
      refine (integral_congr_ae ?_).trans (hWeakEL φ hφ hSupp (hSub.trans hB1SubΩ))
      have h1 : ∀ᵐ p ∂volume, p ∈ Metric.ball p₀ (3.5 * R) → F_t p = v p := (ae_restrict_iff' measurableSet_ball).mp hFtAEv
      have h2 : ∀ᵐ p ∂volume, p ∈ Metric.ball p₀ (3.5 * R) → F_y p = g_y p := (ae_restrict_iff' measurableSet_ball).mp hFyAEgy
      filter_upwards [h1, h2] with p hp1 hp2
      by_cases hpB : p ∈ Metric.ball p₀ R
      · rw [hp1 (hB1Sub35 hpB), hp2 (hB1Sub35 hpB)]
      · have h0 : fderiv ℝ φ p = 0 := image_eq_zero_of_notMem_tsupport fun h' => hpB (hSub (tsupport_fderiv_subset ℝ h'))
        simp [h0]
    obtain ⟨hGCD2, hPartY, hPDE_ball⟩ := satisfiesInverseHeightEquation_of_weakEL_contDiff Metric.isOpen_ball
      (fun p hp => (hGDeriv p hp).1) hFtCD1 hFyCD1
      (fun p hp => by linarith only [hclo, (hFyBndPt p (hB1Sub35 hp)).1]) hWeakEL_F
    refine ⟨R, hRPos, hB1SubΩ, hGCD2, hPDE_ball, fun p hp => ?_⟩
    rw [hPartY p hp]; exact hFyBndPt p (hB1Sub35 hp)
  -- Glue local balls over all `p₀ ∈ Ω`:
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨r, hr, _, hCD2, _, _⟩ := hLocal p hp
    exact (hCD2.contDiffAt (Metric.ball_mem_nhds p hr)).contDiffWithinAt
  · obtain ⟨r, hr, _, _, hPDE_loc, _⟩ := hLocal p hp
    exact hPDE_loc p (Metric.mem_ball_self hr)
  · obtain ⟨r, hr, _, _, _, hBnd_loc⟩ := hLocal p hp
    exact hBnd_loc p (Metric.mem_ball_self hr)

end

end AggarwalHuang

