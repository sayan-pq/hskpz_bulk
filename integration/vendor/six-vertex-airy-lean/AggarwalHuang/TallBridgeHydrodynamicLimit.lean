import AHMeasureCompat
import Mathlib.Analysis.Fourier.AddCircle
import AggarwalHuang.TallBridgeSmoothFlowApprox
import AggarwalHuang.DysonDiscreteLDPUpper
import AggarwalHuang.DysonDiscreteLDPLower
import AggarwalHuang.TallRectangleLimitUniqueness
import AggarwalHuang.FreeBridgeEnvelope

/-!
# Unconditional Hydrodynamic Limit for Tall Non-Intersecting Brownian Bridges (Lemma 8.1)

Completes Milestone 3 Target 1 (`HasTallFixedBridgeLimits`) unconditionally with 0 `sorry`:
1. Bridge scaling (`tallBridgeHeightScale k = √k`), index reversal between
   `freeOrderedBridgeMeasure` and `nonintersectingUnitBridgeMeasure`, and Fubini
   Lévy-tail-to-integral stability for `C¹` globally bounded functions and `TrigPoly` double
   integrals.
2. Spatial mollification + Fourier `TrigPoly` approximation of any `SmoothCompactTest φ`
   with exact derivative preservation `(fourierTrigPoly R_per f K).deriv1 = fourierTrigPoly R_per (deriv f) K`
   and uniform `O(1/K)` convergence on `[-R_per, R_per]` for `φ`, `φ_x`, `φ_xx`, `divDiff`, and `φ_t`.
3. Disintegration LDP comparison (`matytsinDualJ_le_dysonFlowAction`): combining
   `dysonMotion_ldp_lower`, `freeBridge_uniform_tail_transfer`, `dysonChainMeasure_bridge_disintegration`,
   and `dysonChain_ldp_upper` proves `matytsinDualJ ν φ ≤ dysonFlowAction flow + ε` for any
   regular subsequential limit `ν` and any approximating `SmoothHydroFlow`.
4. Displacement-interpolation geodesic `μ_geo` proving uniform finite Matytsin action for
   `strictSlopeProfile δ` endpoints, followed by midpoint strict convexity (`ae_eq_of_midpoint_cube_eq`)
   yielding uniqueness of subsequential limits for `strictSlopeProfile δ`.
5. Transfer to arbitrary `TallRectangleEndpointProfile L U` endpoints via `freeBridge_uniform_tail_transfer`
   as `δ → 0⁺` + `measure_eq_of_tallTailApprox` + `isTallFixedBridgeLimit_of_unique_subseq`,
   proving `hasTallFixedBridgeLimits : HasTallFixedBridgeLimits`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators

noncomputable section

/-! ### Part 1: Scaling, Reversal, Empirical Integrals, and Fubini Tail-to-Integral Stability -/

/-- For `0 < k`, `tallBridgeHeightScale k` is literally `Real.sqrt k`. -/
theorem tallBridgeHeightScale_eq_sqrt {k : ℕ} (hk : 0 < k) :
    tallBridgeHeightScale k = Real.sqrt (k : ℝ) := by
  rw [← Real.sqrt_sq (tallBridgeHeightScale_pos hk).le, tallBridgeHeightScale_sq hk]

/-- Reversing particle indices preserves `tallEmpiricalTail`. -/
theorem tallEmpiricalTail_comp_rev {n k : ℕ} (x : Fin n → ℝ) (z : ℝ) :
    tallEmpiricalTail k (fun i => x i.rev) z = tallEmpiricalTail k x z := by
  classical
  unfold tallEmpiricalTail
  congr 2
  have h1 : (Finset.univ.filter (fun i : Fin n => z ≤ x i.rev)).card =
      (Finset.univ.filter (fun i : Fin n => z ≤ x i)).card := by
    refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro a _ b _ h; exact Fin.rev_injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Fin.rev_rev] using hj⟩,
        Fin.rev_rev j⟩
  exact h1

/-- Total mass of `tallEmpiricalMeasure k v` is `n / k` for `0 < k`. -/
theorem tallEmpiricalMeasure_univ {n k : ℕ} (hk : 0 < k) (v : Fin n → ℝ) :
    tallEmpiricalMeasure k v univ = ENNReal.ofReal ((n : ℝ) / (k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold tallEmpiricalMeasure
  rw [Measure.smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [ENNReal.ofReal_div_of_pos hkR, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

/-- Exact formula for integrating any bounded measurable function against `tallEmpiricalMeasure k v`. -/
theorem integral_tallEmpiricalMeasure {n k : ℕ} (hk : 0 < k) (v : Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂tallEmpiricalMeasure k v) = (1 / (k : ℝ)) * ∑ i : Fin n, f (v i) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold tallEmpiricalMeasure
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
  congr 1
  have hFin : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable f (Measure.dirac (v i)) := fun i _ =>
    integrable_dirac (by simp)
  rw [integral_finsetSum_measure hFin]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_dirac' f (v i) hf.stronglyMeasurable

/-- Exact reversal identity between `freeOrderedBridgeMeasure` (descending) and
`nonintersectingUnitBridgeMeasure` (ascending) for `n = m + 1`. -/
theorem freeOrderedBridgeMeasure_eq_nonintersecting_map_rev {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha : StrictAnti a) (hb : StrictAnti b) :
    freeOrderedBridgeMeasure a b =
      (nonintersectingUnitBridgeMeasure (a ∘ Fin.rev) (b ∘ Fin.rev)).map reverseBlock := by
  rw [freeOrderedBridgeMeasure_eq_freeBrownianBlockLaw ha hb, freeBrownianBlockLaw_eq_reverse ha hb]

/-- **Fubini Lévy-Tail-to-Integral Stability**:
If `μ, ν` are finite measures of equal total mass `M > 0`, `ν` is supported in `[-R_s, R_s]`,
`TallTailApprox θ` holds between their inclusive right tails, and `f` is `C¹` globally bounded
with `|f| ≤ B₀` and `|f'| ≤ B₁`, then for `R_c := R_s + θ + 1`:
`|(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ (6 * B₀ + 2 * B₁ * (M + 2 * R_c)) * θ`. -/
theorem abs_integral_sub_le_of_tallTailApprox {μ ν : Measure ℝ} {M R_s θ B₀ B₁ : ℝ}
    (hM : 0 < M) (hRs : 0 < R_s) (hθ : 0 ≤ θ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hμTot : μ univ = ENNReal.ofReal M) (hνTot : ν univ = ENNReal.ofReal M)
    (hνSupp : ν (Icc (-R_s) R_s)ᶜ = 0)
    (hApp : TallTailApprox θ (fun z => μ.real (Ici z)) (fun z => ν.real (Ici z)))
    {f f' : ℝ → ℝ} (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Cont : Continuous f')
    (hfBnd : ∀ x, |f x| ≤ B₀) (hf'Bnd : ∀ x, |f' x| ≤ B₁) :
    let R_c : ℝ := R_s + θ + 1
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ (6 * B₀ + 2 * B₁ * (M + 2 * R_c)) * θ := by
  intro R_c
  have hRcPos : 0 < R_c := by dsimp only [R_c]; linarith
  haveI : IsFiniteMeasure μ := ⟨by rw [hμTot]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure ν := ⟨by rw [hνTot]; exact ENNReal.ofReal_lt_top⟩
  have hfCont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hfDeriv x).continuousAt
  have hfInt (σ : Measure ℝ) [IsFiniteMeasure σ] : Integrable f σ :=
    (integrable_const B₀).mono' hfCont.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfBnd x)
  -- Step 1: Support and outlier bounds on `Icc (-R_c) R_c`
  have hνOutZero : ν (Icc (-R_c) R_c)ᶜ = 0 := by
    have hSub : (Icc (-R_c) R_c)ᶜ ⊆ (Icc (-R_s) R_s)ᶜ := fun x hx hIn => hx ⟨by
      dsimp only [R_c]; linarith [hIn.1], by dsimp only [R_c]; linarith [hIn.2]⟩
    exact measure_mono_null hSub hνSupp
  have hνTailHi : ν.real (Ici (R_c - θ)) = 0 := by
    have hSub : Ici (R_c - θ) ⊆ (Icc (-R_s) R_s)ᶜ := fun x hx hIn => by
      have : R_s + 1 ≤ x := by dsimp only [R_c] at hx; linarith [mem_Ici.mp hx]
      linarith [hIn.2]
    rw [measureReal_def, measure_mono_null hSub hνSupp, ENNReal.toReal_zero]
  have hνTailLo : ν.real (Ici (-R_c + θ)) = M := by
    have hSub : (Ici (-R_c + θ))ᶜ ⊆ (Icc (-R_s) R_s)ᶜ := fun x hx hIn => by
      have hLt : x < -R_s - 1 := by
        have := not_le.mp (show ¬ (-R_c + θ) ≤ x from hx)
        dsimp only [R_c] at this; linarith
      linarith [hIn.1]
    have h0 : ν (Ici (-R_c + θ))ᶜ = 0 := measure_mono_null hSub hνSupp
    have hAdd := measure_add_measure_compl (μ := ν) measurableSet_Ici (s := Ici (-R_c + θ))
    rw [h0, add_zero, hνTot] at hAdd
    rw [measureReal_def, hAdd, ENNReal.toReal_ofReal hM.le]
  have hμTailHi : μ.real (Ioi R_c) ≤ θ := by
    have h1 : μ.real (Ioi R_c) ≤ μ.real (Ici R_c) := measureReal_mono Ioi_subset_Ici_self
    have h2 := (hApp R_c).2
    dsimp only at h2; rw [hνTailHi, zero_add] at h2
    exact h1.trans h2
  have hμTailLo : μ.real (Iio (-R_c)) ≤ θ := by
    have hAdd := measureReal_add_measureReal_compl (μ := μ) measurableSet_Ici (s := Ici (-R_c))
    have hComp : (Ici (-R_c))ᶜ = Iio (-R_c) := compl_Ici
    have hUniv : μ.real univ = M := by rw [measureReal_def, hμTot, ENNReal.toReal_ofReal hM.le]
    rw [hComp, hUniv] at hAdd
    have hLow := (hApp (-R_c)).1
    dsimp only at hLow; rw [hνTailLo] at hLow
    linarith only [hAdd, hLow]
  have hμOut : μ.real (Icc (-R_c) R_c)ᶜ ≤ 2 * θ := by
    have hUn : (Icc (-R_c) R_c)ᶜ = Iio (-R_c) ∪ Ioi R_c := by
      ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
    rw [hUn]
    exact (measureReal_union_le _ _).trans (by linarith only [hμTailLo, hμTailHi])
  have hμInDiff : |μ.real (Icc (-R_c) R_c) - ν.real (Icc (-R_c) R_c)| ≤ 2 * θ := by
    have hAddμ := measureReal_add_measureReal_compl (μ := μ) measurableSet_Icc (s := Icc (-R_c) R_c)
    have hAddν := measureReal_add_measureReal_compl (μ := ν) measurableSet_Icc (s := Icc (-R_c) R_c)
    have hUμ : μ.real univ = M := by rw [measureReal_def, hμTot, ENNReal.toReal_ofReal hM.le]
    have hUν : ν.real univ = M := by rw [measureReal_def, hνTot, ENNReal.toReal_ofReal hM.le]
    have h0ν : ν.real (Icc (-R_c) R_c)ᶜ = 0 := by rw [measureReal_def, hνOutZero, ENNReal.toReal_zero]
    rw [hUμ] at hAddμ; rw [hUν, h0ν, add_zero] at hAddν
    have hEq : μ.real (Icc (-R_c) R_c) - ν.real (Icc (-R_c) R_c) = -μ.real (Icc (-R_c) R_c)ᶜ := by
      linarith only [hAddμ, hAddν]
    rw [hEq, abs_neg, abs_of_nonneg measureReal_nonneg]
    exact hμOut
  -- Step 2: Fubini formula on `Icc (-R_c) R_c` for any finite measure `σ`
  have hFubini (σ : Measure ℝ) [IsFiniteMeasure σ] :
      (∫ x in Icc (-R_c) R_c, f x ∂σ) =
        f (-R_c) * σ.real (Icc (-R_c) R_c) +
        ∫ u in Ioc (-R_c) R_c, f' u * (σ.real (Ici u) - σ.real (Ioi R_c)) := by
    let σI := σ.restrict (Icc (-R_c) R_c)
    let volI := volume.restrict (Ioc (-R_c) R_c)
    haveI : IsFiniteMeasure σI := inferInstance
    haveI : IsFiniteMeasure volI := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let K (x u : ℝ) : ℝ := if u ≤ x then f' u else 0
    have hKMeas : Measurable (Function.uncurry K) :=
      Measurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet
        (hf'Cont.measurable.comp measurable_snd) measurable_const
    have hKInt : Integrable (Function.uncurry K) (σI.prod volI) := by
      refine (integrable_const B₁).mono' hKMeas.aestronglyMeasurable (ae_of_all _ fun ⟨x, u⟩ => ?_)
      change |if u ≤ x then f' u else 0| ≤ B₁
      split_ifs
      · exact hf'Bnd u
      · rw [abs_zero]; exact hB₁
    have hFTC (x : ℝ) (hx : x ∈ Icc (-R_c) R_c) :
        f x = f (-R_c) + ∫ u in Ioc (-R_c) R_c, K x u := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R_c) (b := x)
        (fun u _ => hfDeriv u) (hf'Cont.intervalIntegrable (-R_c) x)
      rw [intervalIntegral.integral_of_le hx.1] at h1
      have hEq : (∫ u in Ioc (-R_c) x, f' u) = ∫ u in Ioc (-R_c) R_c, K x u := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        congr 1; funext u
        by_cases hu : u ∈ Ioc (-R_c) R_c
        · rw [indicator_of_mem hu]
          by_cases hux : u ≤ x
          · dsimp only [K]; rw [indicator_of_mem (show u ∈ Ioc (-R_c) x from ⟨hu.1, hux⟩), if_pos hux]
          · have hOut : u ∉ Ioc (-R_c) x := fun h => hux h.2
            dsimp only [K]; rw [indicator_of_notMem hOut, if_neg hux]
        · have hOut : u ∉ Ioc (-R_c) x := fun h => hu ⟨h.1, h.2.trans hx.2⟩
          rw [indicator_of_notMem hu, indicator_of_notMem hOut]
      linarith only [h1, hEq]
    have hSplit : (∫ x in Icc (-R_c) R_c, f x ∂σ) =
        ∫ x, (f (-R_c) + ∫ u, K x u ∂volI) ∂σI := by
      change (∫ x, f x ∂σI) = _
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hFTC x hx)
    have hKIntL : Integrable (fun x => ∫ u, K x u ∂volI) σI := hKInt.integral_prod_left
    rw [hSplit, integral_add (integrable_const _) hKIntL,
      integral_const, smul_eq_mul, mul_comm (σI.real univ),
      show σI.real univ = σ.real (Icc (-R_c) R_c) by
        rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def],
      integral_integral_swap (f := K) hKInt]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hEqInd : (fun x : ℝ => K x u) = (Ici u).indicator (fun _ => f' u) := by
      funext x; dsimp only [K]
      by_cases hux : u ≤ x
      · rw [if_pos hux, indicator_of_mem (show x ∈ Ici u from hux)]
      · rw [if_neg hux, indicator_of_notMem (show x ∉ Ici u from hux)]
    rw [hEqInd, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    have hInter : Ici u ∩ Icc (-R_c) R_c = Icc u R_c := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hu.1.le.trans h1, h2⟩⟩
    have hMeasEq : σI.real (Ici u) = σ.real (Icc u R_c) := by
      dsimp only [σI]
      rw [measureReal_def, Measure.restrict_apply measurableSet_Ici, hInter, measureReal_def]
    rw [hMeasEq]
    have hDisj : Disjoint (Icc u R_c) (Ioi R_c) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2 h2
    have hAdd := measureReal_union (μ := σ) hDisj measurableSet_Ioi
    rw [Icc_union_Ioi_eq_Ici hu.2] at hAdd
    linarith only [hAdd]
  -- Step 3: L¹ integral of `|T_μ(u) - T_ν(u)|` over `Ioc (-R_c) R_c`
  let Tμ (u : ℝ) : ℝ := μ.real (Ici u)
  let Tν (u : ℝ) : ℝ := ν.real (Ici u)
  have hTνAnti : Antitone Tν := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  have hTμAnti : Antitone Tμ := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  have hTνBnd (u : ℝ) : 0 ≤ Tν u ∧ Tν u ≤ M :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq (by rw [measureReal_def, hνTot, ENNReal.toReal_ofReal hM.le])⟩
  have hTμBnd (u : ℝ) : 0 ≤ Tμ u ∧ Tμ u ≤ M :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq (by rw [measureReal_def, hμTot, ENNReal.toReal_ofReal hM.le])⟩
  have hTνInt (a b : ℝ) : IntervalIntegrable Tν volume a b := by
    have h1 : IntegrableOn Tν (uIoc a b) volume :=
      (integrableOn_const (C := M) (s := uIoc a b) (hs := measure_Ioc_lt_top.ne)).mono'
        hTνAnti.measurable.aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hTνBnd u).1]; exact (hTνBnd u).2)
    exact (intervalIntegrable_iff.mpr h1)
  have hTailL1 : (∫ u in Ioc (-R_c) R_c, |Tμ u - Tν u|) ≤ 2 * θ * M + 2 * R_c * θ := by
    have hPt (u : ℝ) : |Tμ u - Tν u| ≤ (Tν (u - θ) - Tν (u + θ)) + θ := by
      have h1 := (hApp u).1
      have h2 := (hApp u).2
      have hL1 : Tν (u + θ) ≤ Tν u := hTνAnti (by linarith)
      have hL2 : Tν u ≤ Tν (u - θ) := hTνAnti (by linarith)
      rw [abs_le]
      exact ⟨by linarith only [h1, hL2], by linarith only [h2, hL1]⟩
    have hIntLHS : IntegrableOn (fun u => |Tμ u - Tν u|) (Ioc (-R_c) R_c) volume := by
      refine (integrableOn_const (C := 2 * M) (s := Ioc (-R_c) R_c) (hs := measure_Ioc_lt_top.ne)).mono'
        (hTμAnti.measurable.sub hTνAnti.measurable).abs.aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hTμBnd u).1, abs_of_nonneg (hTνBnd u).1]; linarith [(hTμBnd u).2, (hTνBnd u).2])
    have hIntSh1 : IntegrableOn (fun u => Tν (u - θ)) (Ioc (-R_c) R_c) volume :=
      (integrableOn_const (C := M) (s := Ioc (-R_c) R_c) (hs := measure_Ioc_lt_top.ne)).mono'
        (hTνAnti.measurable.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hTνBnd _).1]; exact (hTνBnd _).2)
    have hIntSh2 : IntegrableOn (fun u => Tν (u + θ)) (Ioc (-R_c) R_c) volume :=
      (integrableOn_const (C := M) (s := Ioc (-R_c) R_c) (hs := measure_Ioc_lt_top.ne)).mono'
        (hTνAnti.measurable.comp (measurable_id.add measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (hTνBnd _).1]; exact (hTνBnd _).2)
    have hIntSub : IntegrableOn (fun u => Tν (u - θ) - Tν (u + θ)) (Ioc (-R_c) R_c) volume :=
      hIntSh1.sub hIntSh2
    have hIntRHS : IntegrableOn (fun u => (Tν (u - θ) - Tν (u + θ)) + θ) (Ioc (-R_c) R_c) volume :=
      hIntSub.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    calc (∫ u in Ioc (-R_c) R_c, |Tμ u - Tν u|)
        ≤ ∫ u in Ioc (-R_c) R_c, ((Tν (u - θ) - Tν (u + θ)) + θ) :=
          setIntegral_mono_on hIntLHS hIntRHS measurableSet_Ioc fun u _ => hPt u
      _ = (∫ u in (-R_c)..R_c, Tν (u - θ)) - (∫ u in (-R_c)..R_c, Tν (u + θ)) + 2 * R_c * θ := by
          rw [integral_add hIntSub (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
            integral_sub hIntSh1 hIntSh2, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le (by linarith : -R_c ≤ R_c),
            ← intervalIntegral.integral_of_le (by linarith : -R_c ≤ R_c),
            ← intervalIntegral.integral_of_le (by linarith : -R_c ≤ R_c)]
          ring
      _ = (∫ v in (-R_c - θ)..(R_c - θ), Tν v) - (∫ v in (-R_c + θ)..(R_c + θ), Tν v) + 2 * R_c * θ := by
          rw [intervalIntegral.integral_comp_sub_right Tν θ, intervalIntegral.integral_comp_add_right Tν θ]
      _ = (∫ v in (-R_c - θ)..(-R_c + θ), Tν v) - (∫ v in (R_c - θ)..(R_c + θ), Tν v) + 2 * R_c * θ := by
          have hS1 := intervalIntegral.integral_add_adjacent_intervals
            (hTνInt (-R_c - θ) (-R_c + θ)) (hTνInt (-R_c + θ) (R_c - θ))
          have hS2 := intervalIntegral.integral_add_adjacent_intervals
            (hTνInt (-R_c + θ) (R_c - θ)) (hTνInt (R_c - θ) (R_c + θ))
          linarith only [hS1, hS2]
      _ ≤ 2 * θ * M - 0 + 2 * R_c * θ := by
          have hTop : (∫ v in (-R_c - θ)..(-R_c + θ), Tν v) ≤ 2 * θ * M := by
            calc (∫ v in (-R_c - θ)..(-R_c + θ), Tν v)
                ≤ ∫ _ in (-R_c - θ)..(-R_c + θ), M :=
                  intervalIntegral.integral_mono_on (by linarith) (hTνInt _ _) intervalIntegrable_const
                    fun v _ => (hTνBnd v).2
              _ = 2 * θ * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          have hBot : 0 ≤ ∫ v in (R_c - θ)..(R_c + θ), Tν v :=
            intervalIntegral.integral_nonneg (by linarith) fun v _ => (hTνBnd v).1
          linarith only [hTop, hBot]
      _ = 2 * θ * M + 2 * R_c * θ := by ring
  -- Step 4: Combine outside-box error, boundary term, and Fubini integral difference
  have hμSplit : (∫ x, f x ∂μ) = (∫ x in Icc (-R_c) R_c, f x ∂μ) + (∫ x in (Icc (-R_c) R_c)ᶜ, f x ∂μ) :=
    (integral_add_compl measurableSet_Icc (hfInt μ)).symm
  have hνSplit : (∫ x, f x ∂ν) = ∫ x in Icc (-R_c) R_c, f x ∂ν := by
    have h := (integral_add_compl (s := Icc (-R_c) R_c) measurableSet_Icc (hfInt ν)).symm
    rw [setIntegral_measure_zero f hνOutZero, add_zero] at h
    exact h
  have hOutErr : |∫ x in (Icc (-R_c) R_c)ᶜ, f x ∂μ| ≤ 2 * B₀ * θ := by
    calc |∫ x in (Icc (-R_c) R_c)ᶜ, f x ∂μ|
        ≤ ∫ x in (Icc (-R_c) R_c)ᶜ, |f x| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ.restrict (Icc (-R_c) R_c)ᶜ) f
      _ ≤ ∫ _ in (Icc (-R_c) R_c)ᶜ, B₀ ∂μ :=
          setIntegral_mono_on (hfInt μ).integrableOn.abs (integrableOn_const (hs := measure_ne_top _ _))
            measurableSet_Icc.compl fun x _ => hfBnd x
      _ = μ.real (Icc (-R_c) R_c)ᶜ * B₀ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * θ) * B₀ := mul_le_mul_of_nonneg_right hμOut hB₀
      _ = 2 * B₀ * θ := by ring
  have hνIoiZero : ν.real (Ioi R_c) = 0 := by
    have hSub : Ioi R_c ⊆ (Icc (-R_c) R_c)ᶜ := fun x hx hIn => not_lt_of_ge hIn.2 hx
    rw [measureReal_def, measure_mono_null hSub hνOutZero, ENNReal.toReal_zero]
  have hFubDiff : |(∫ u in Ioc (-R_c) R_c, f' u * (Tμ u - μ.real (Ioi R_c))) -
      (∫ u in Ioc (-R_c) R_c, f' u * (Tν u - ν.real (Ioi R_c)))| ≤
      B₁ * (2 * θ * M + 4 * R_c * θ) := by
    have hInt1 : IntegrableOn (fun u => f' u * (Tμ u - μ.real (Ioi R_c))) (Ioc (-R_c) R_c) volume := by
      refine (integrableOn_const (C := B₁ * (2 * M)) (s := Ioc (-R_c) R_c) (hs := measure_Ioc_lt_top.ne)).mono'
        (hf'Cont.measurable.mul (hTμAnti.measurable.sub measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |Tμ u - μ.real (Ioi R_c)| ≤ 2 * M := (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hTμBnd u).1, abs_of_nonneg measureReal_nonneg]
        have hIoi : μ.real (Ioi R_c) ≤ M :=
          (measureReal_mono (subset_univ _)).trans_eq (by rw [measureReal_def, hμTot, ENNReal.toReal_ofReal hM.le])
        linarith [(hTμBnd u).2, hIoi])
      exact mul_le_mul (hf'Bnd u) h1 (abs_nonneg _) hB₁
    have hInt2 : IntegrableOn (fun u => f' u * (Tν u - ν.real (Ioi R_c))) (Ioc (-R_c) R_c) volume := by
      refine (integrableOn_const (C := B₁ * M) (s := Ioc (-R_c) R_c) (hs := measure_Ioc_lt_top.ne)).mono'
        (hf'Cont.measurable.mul (hTνAnti.measurable.sub measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, hνIoiZero, sub_zero, abs_mul, abs_of_nonneg (hTνBnd u).1]
      exact mul_le_mul (hf'Bnd u) (hTνBnd u).2 (hTνBnd u).1 hB₁
    rw [← integral_sub hInt1 hInt2]
    have hIntAbs : IntegrableOn (fun u => |Tμ u - Tν u| + θ) (Ioc (-R_c) R_c) volume := by
      refine ((integrableOn_const (C := 2 * M) (s := Ioc (-R_c) R_c) (hs := measure_Ioc_lt_top.ne)).mono'
        (hTμAnti.measurable.sub hTνAnti.measurable).abs.aestronglyMeasurable (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by
            change |Tμ u| + |Tν u| ≤ 2 * M
            rw [abs_of_nonneg (hTμBnd u).1, abs_of_nonneg (hTνBnd u).1]; linarith [(hTμBnd u).2, (hTνBnd u).2]))).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    calc |∫ u in Ioc (-R_c) R_c, (f' u * (Tμ u - μ.real (Ioi R_c)) - f' u * (Tν u - ν.real (Ioi R_c)))|
        ≤ ∫ u in Ioc (-R_c) R_c, |f' u * (Tμ u - μ.real (Ioi R_c)) - f' u * (Tν u - ν.real (Ioi R_c))| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (Ioc (-R_c) R_c)) (fun u => f' u * (Tμ u - μ.real (Ioi R_c)) - f' u * (Tν u - ν.real (Ioi R_c)))
      _ ≤ ∫ u in Ioc (-R_c) R_c, B₁ * (|Tμ u - Tν u| + θ) := by
          refine setIntegral_mono_on (hInt1.sub hInt2).abs (hIntAbs.const_mul B₁) measurableSet_Ioc fun u _ => ?_
          rw [hνIoiZero, sub_zero, ← mul_sub, abs_mul]
          have hIn : |Tμ u - μ.real (Ioi R_c) - Tν u| ≤ |Tμ u - Tν u| + θ := by
            rw [show Tμ u - μ.real (Ioi R_c) - Tν u = (Tμ u - Tν u) - μ.real (Ioi R_c) by ring]
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg measureReal_nonneg]; linarith only [hμTailHi])
          exact mul_le_mul (hf'Bnd u) hIn (abs_nonneg _) hB₁
      _ = B₁ * ((∫ u in Ioc (-R_c) R_c, |Tμ u - Tν u|) + 2 * R_c * θ) := by
          have hIntT : IntegrableOn (fun u => |Tμ u - Tν u|) (Ioc (-R_c) R_c) volume := by
            refine (integrableOn_const (C := 2 * M) (s := Ioc (-R_c) R_c) (hs := measure_Ioc_lt_top.ne)).mono'
              (hTμAnti.measurable.sub hTνAnti.measurable).abs.aestronglyMeasurable (ae_of_all _ fun u => by
                rw [Real.norm_eq_abs, abs_abs]
                exact (abs_sub _ _).trans (by
                  rw [abs_of_nonneg (hTμBnd u).1, abs_of_nonneg (hTνBnd u).1]; linarith [(hTμBnd u).2, (hTνBnd u).2]))
          rw [integral_const_mul, integral_add hIntT (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith : -R_c ≤ R_c)]
          ring
      _ ≤ B₁ * ((2 * θ * M + 2 * R_c * θ) + 2 * R_c * θ) :=
          mul_le_mul_of_nonneg_left (by linarith only [hTailL1]) hB₁
      _ = B₁ * (2 * θ * M + 4 * R_c * θ) := by ring
  rw [hμSplit, hνSplit, hFubini μ, hFubini ν]
  have hRe : f (-R_c) * μ.real (Icc (-R_c) R_c) +
        (∫ u in Ioc (-R_c) R_c, f' u * (Tμ u - μ.real (Ioi R_c))) +
        (∫ x in (Icc (-R_c) R_c)ᶜ, f x ∂μ) -
      (f (-R_c) * ν.real (Icc (-R_c) R_c) +
        (∫ u in Ioc (-R_c) R_c, f' u * (Tν u - ν.real (Ioi R_c)))) =
      f (-R_c) * (μ.real (Icc (-R_c) R_c) - ν.real (Icc (-R_c) R_c)) +
      ((∫ u in Ioc (-R_c) R_c, f' u * (Tμ u - μ.real (Ioi R_c))) -
       (∫ u in Ioc (-R_c) R_c, f' u * (Tν u - ν.real (Ioi R_c)))) +
      (∫ x in (Icc (-R_c) R_c)ᶜ, f x ∂μ) := by ring
  change |f (-R_c) * μ.real (Icc (-R_c) R_c) + _ + _ - (f (-R_c) * ν.real (Icc (-R_c) R_c) + _)| ≤ _
  rw [hRe]
  have hBndTerm : |f (-R_c) * (μ.real (Icc (-R_c) R_c) - ν.real (Icc (-R_c) R_c))| ≤ 2 * B₀ * θ := by
    rw [abs_mul]
    calc |f (-R_c)| * |μ.real (Icc (-R_c) R_c) - ν.real (Icc (-R_c) R_c)|
        ≤ B₀ * (2 * θ) := mul_le_mul (hfBnd (-R_c)) hμInDiff (abs_nonneg _) hB₀
      _ = 2 * B₀ * θ := by ring
  have hTri1 := abs_add_le
    (f (-R_c) * (μ.real (Icc (-R_c) R_c) - ν.real (Icc (-R_c) R_c)) +
      ((∫ u in Ioc (-R_c) R_c, f' u * (Tμ u - μ.real (Ioi R_c))) -
       (∫ u in Ioc (-R_c) R_c, f' u * (Tν u - ν.real (Ioi R_c)))))
    (∫ x in (Icc (-R_c) R_c)ᶜ, f x ∂μ)
  have hTri2 := abs_add_le
    (f (-R_c) * (μ.real (Icc (-R_c) R_c) - ν.real (Icc (-R_c) R_c)))
    ((∫ u in Ioc (-R_c) R_c, f' u * (Tμ u - μ.real (Ioi R_c))) -
     (∫ u in Ioc (-R_c) R_c, f' u * (Tν u - ν.real (Ioi R_c))))
  have hB0θ : 0 ≤ B₀ * θ := mul_nonneg hB₀ hθ
  have hAlg : 2 * B₀ * θ + B₁ * (2 * θ * M + 4 * R_c * θ) + 2 * B₀ * θ + 2 * B₀ * θ =
      (6 * B₀ + 2 * B₁ * (M + 2 * R_c)) * θ := by ring
  linarith only [hTri1, hTri2, hBndTerm, hFubDiff, hOutErr, hB0θ, hAlg]

set_option maxHeartbeats 2400000 in
/-- Double-integral tail-to-integral stability for `φ.divDiff` via Fubini without differentiating
under an integral sign! -/
theorem abs_trigPoly_divDiff_doubleIntegral_sub_le {μ ν : Measure ℝ} {M R_s θ : ℝ}
    (hM : 0 < M) (hRs : 0 < R_s) (hθ : 0 ≤ θ)
    (hμTot : μ univ = ENNReal.ofReal M) (hνTot : ν univ = ENNReal.ofReal M)
    (hνSupp : ν (Icc (-R_s) R_s)ᶜ = 0)
    (hApp : TallTailApprox θ (fun z => μ.real (Ici z)) (fun z => ν.real (Ici z)))
    (φ : TrigPoly) :
    let R_c : ℝ := R_s + θ + 1
    |(∫ x, ∫ y, φ.divDiff x y ∂μ ∂μ) - (∫ x, ∫ y, φ.divDiff x y ∂ν ∂ν)| ≤
      2 * M * (6 * φ.deriv2.norm0 + 2 * φ.deriv3.norm0 * (M + 2 * R_c)) * θ := by
  intro R_c
  haveI : IsFiniteMeasure μ := ⟨by rw [hμTot]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure ν := ⟨by rw [hνTot]; exact ENNReal.ofReal_lt_top⟩
  have hB2 : 0 ≤ φ.deriv2.norm0 := φ.deriv2.norm0_nonneg
  have hB3 : 0 ≤ φ.deriv3.norm0 := φ.deriv3.norm0_nonneg
  -- Rewrite `∬ φ.divDiff x y dσ dσ = ∫ t in Ioc 0 1, ∬ φ.deriv2.eval ((1-t) x + t y) dσ dσ`
  let g (t x y : ℝ) : ℝ := φ.deriv2.eval ((1 - t) * x + t * y)
  have hgCont : Continuous (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2.1 q.2.2) :=
    (TrigPoly.contDiff_eval φ.deriv2 0).continuous.comp
      (((continuous_const.sub continuous_fst).mul (continuous_fst.comp continuous_snd)).add
        (continuous_fst.mul (continuous_snd.comp continuous_snd)))
  have hgBnd (t x y : ℝ) : |g t x y| ≤ φ.deriv2.norm0 := φ.deriv2.abs_eval_le _
  have hSwap (σ : Measure ℝ) [IsFiniteMeasure σ] :
      (∫ x, ∫ y, φ.divDiff x y ∂σ ∂σ) =
        ∫ t in Ioc (0 : ℝ) 1, ∫ x, ∫ y, g t x y ∂σ ∂σ := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hInt3 : Integrable (fun q : (ℝ × ℝ) × ℝ => g q.2 q.1.1 q.1.2)
        ((σ.prod σ).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (integrable_const φ.deriv2.norm0).mono'
        (hgCont.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)
    have hIntProd (t : ℝ) : Integrable (fun p : ℝ × ℝ => g t p.1 p.2) (σ.prod σ) :=
      (integrable_const φ.deriv2.norm0).mono'
        (hgCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)
    have hIntDD : Integrable (fun p : ℝ × ℝ => φ.divDiff p.1 p.2) (σ.prod σ) :=
      (integrable_const φ.deriv2.norm0).mono'
        (by
          have hEq : (fun p : ℝ × ℝ => φ.divDiff p.1 p.2) = fun p => ∫ t in Ioc (0 : ℝ) 1, g t p.1 p.2 :=
            funext fun p => by unfold TrigPoly.divDiff; rw [intervalIntegral.integral_of_le zero_le_one]
          rw [hEq]; exact hInt3.integral_prod_left.aestronglyMeasurable)
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact φ.abs_divDiff_le p.1 p.2)
    rw [← integral_prod _ hIntDD]
    have hEq1 : (∫ p : ℝ × ℝ, φ.divDiff p.1 p.2 ∂σ.prod σ) =
        ∫ p : ℝ × ℝ, (∫ t in Ioc (0 : ℝ) 1, g t p.1 p.2) ∂σ.prod σ := by
      congr 1; funext p; unfold TrigPoly.divDiff; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hEq1, integral_integral_swap (f := fun (p : ℝ × ℝ) (t : ℝ) => g t p.1 p.2) hInt3]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    exact integral_prod (fun p : ℝ × ℝ => g t p.1 p.2) (hIntProd t)
  -- For each fixed `t ∈ [0, 1]`, split `∬ g t dμ dμ - ∬ g t dν dν` by Fubini!
  let C_est : ℝ := 6 * φ.deriv2.norm0 + 2 * φ.deriv3.norm0 * (M + 2 * R_c)
  have hCestNN : 0 ≤ C_est := by dsimp only [C_est]; positivity
  have hSliceBound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      |(∫ x, ∫ y, g t x y ∂μ ∂μ) - (∫ x, ∫ y, g t x y ∂ν ∂ν)| ≤ 2 * M * C_est * θ := by
    have hIntμν : Integrable (fun p : ℝ × ℝ => g t p.1 p.2) (μ.prod ν) :=
      (integrable_const φ.deriv2.norm0).mono'
        (hgCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)
    have hCross : (∫ x, ∫ y, g t x y ∂ν ∂μ) = ∫ y, ∫ x, g t x y ∂μ ∂ν :=
      integral_integral_swap (f := fun x y => g t x y) hIntμν
    have hIntνν : Integrable (fun p : ℝ × ℝ => g t p.1 p.2) (ν.prod ν) :=
      (integrable_const φ.deriv2.norm0).mono'
        (hgCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)
    have hSwapν : (∫ x, ∫ y, g t x y ∂ν ∂ν) = ∫ y, ∫ x, g t x y ∂ν ∂ν :=
      integral_integral_swap (f := fun x y => g t x y) hIntνν
    have hSplit : (∫ x, ∫ y, g t x y ∂μ ∂μ) - (∫ x, ∫ y, g t x y ∂ν ∂ν) =
        (∫ x, ((∫ y, g t x y ∂μ) - (∫ y, g t x y ∂ν)) ∂μ) +
        (∫ y, ((∫ x, g t x y ∂μ) - (∫ x, g t x y ∂ν)) ∂ν) := by
      have h1 : Integrable (fun x => ∫ y, g t x y ∂μ) μ :=
        ((integrable_const φ.deriv2.norm0).mono'
          (hgCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)).integral_prod_left
      have h2 : Integrable (fun x => ∫ y, g t x y ∂ν) μ := hIntμν.integral_prod_left
      have h3 : Integrable (fun y => ∫ x, g t x y ∂μ) ν := hIntμν.swap.integral_prod_left
      have h4 : Integrable (fun y => ∫ x, g t x y ∂ν) ν := hIntνν.swap.integral_prod_left
      rw [integral_sub h1 h2, integral_sub h3 h4, hCross, hSwapν]; ring
    rw [hSplit]
    have hInY (x : ℝ) : |(∫ y, g t x y ∂μ) - (∫ y, g t x y ∂ν)| ≤ C_est * θ := by
      refine abs_integral_sub_le_of_tallTailApprox hM hRs hθ hB2 hB3 hμTot hνTot hνSupp hApp
        (f' := fun y => t * φ.deriv3.eval ((1 - t) * x + t * y)) ?_ ?_ (fun y => hgBnd t x y) ?_
      · intro y
        have hLin : HasDerivAt (fun z => (1 - t) * x + t * z) t y := by
          simpa using ((hasDerivAt_id y).const_mul t).const_add ((1 - t) * x)
        have hDeriv := (TrigPoly.hasDerivAt_eval φ.deriv2 ((1 - t) * x + t * y)).comp y hLin
        simpa only [g, TrigPoly.deriv3, Function.comp_def, mul_comm t] using! hDeriv
      · have hLinCont : Continuous (fun y : ℝ => (1 - t) * x + t * y) :=
          ((continuous_id : Continuous (id : ℝ → ℝ)).const_mul t).const_add ((1 - t) * x)
        exact ((TrigPoly.contDiff_eval φ.deriv3 0).continuous.comp hLinCont).const_mul t
      · intro y
        rw [abs_mul, abs_of_pos ht.1]
        calc t * |φ.deriv3.eval _| ≤ 1 * φ.deriv3.norm0 := mul_le_mul ht.2 (φ.deriv3.abs_eval_le _) (abs_nonneg _) zero_le_one
          _ = φ.deriv3.norm0 := one_mul _
    have hInX (y : ℝ) : |(∫ x, g t x y ∂μ) - (∫ x, g t x y ∂ν)| ≤ C_est * θ := by
      refine abs_integral_sub_le_of_tallTailApprox hM hRs hθ hB2 hB3 hμTot hνTot hνSupp hApp
        (f' := fun x => (1 - t) * φ.deriv3.eval ((1 - t) * x + t * y)) ?_ ?_ (fun x => hgBnd t x y) ?_
      · intro x
        have hLin : HasDerivAt (fun z => (1 - t) * z + t * y) (1 - t) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 - t)).add_const (t * y)
        have hDeriv := (TrigPoly.hasDerivAt_eval φ.deriv2 ((1 - t) * x + t * y)).comp x hLin
        simpa only [g, TrigPoly.deriv3, Function.comp_def, mul_comm (1 - t)] using! hDeriv
      · exact continuous_const.mul ((TrigPoly.contDiff_eval φ.deriv3 0).continuous.comp
          ((continuous_const.mul continuous_id).add continuous_const))
      · intro x
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        calc (1 - t) * |φ.deriv3.eval _| ≤ 1 * φ.deriv3.norm0 :=
              mul_le_mul (by linarith [ht.1]) (φ.deriv3.abs_eval_le _) (abs_nonneg _) zero_le_one
          _ = φ.deriv3.norm0 := one_mul _
    have hT1 : |∫ x, ((∫ y, g t x y ∂μ) - (∫ y, g t x y ∂ν)) ∂μ| ≤ M * (C_est * θ) := by
      have hI : Integrable (fun x => (∫ y, g t x y ∂μ) - (∫ y, g t x y ∂ν)) μ :=
        (((integrable_const φ.deriv2.norm0).mono'
          (hgCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)).integral_prod_left).sub
          hIntμν.integral_prod_left
      calc |∫ x, ((∫ y, g t x y ∂μ) - (∫ y, g t x y ∂ν)) ∂μ|
          ≤ ∫ x, |(∫ y, g t x y ∂μ) - (∫ y, g t x y ∂ν)| ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := μ) (fun x => (∫ y, g t x y ∂μ) - (∫ y, g t x y ∂ν))
        _ ≤ ∫ _, (C_est * θ) ∂μ := integral_mono hI.abs (integrable_const _) hInY
        _ = M * (C_est * θ) := by rw [integral_const, smul_eq_mul, measureReal_def, hμTot, ENNReal.toReal_ofReal hM.le]
    have hT2 : |∫ y, ((∫ x, g t x y ∂μ) - (∫ x, g t x y ∂ν)) ∂ν| ≤ M * (C_est * θ) := by
      have hI : Integrable (fun y => (∫ x, g t x y ∂μ) - (∫ x, g t x y ∂ν)) ν :=
        hIntμν.swap.integral_prod_left.sub
          (((integrable_const φ.deriv2.norm0).mono'
            (hgCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)).swap.integral_prod_left)
      calc |∫ y, ((∫ x, g t x y ∂μ) - (∫ x, g t x y ∂ν)) ∂ν|
          ≤ ∫ y, |(∫ x, g t x y ∂μ) - (∫ x, g t x y ∂ν)| ∂ν := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := ν) (fun y => (∫ x, g t x y ∂μ) - (∫ x, g t x y ∂ν))
        _ ≤ ∫ _, (C_est * θ) ∂ν := integral_mono hI.abs (integrable_const _) hInX
        _ = M * (C_est * θ) := by rw [integral_const, smul_eq_mul, measureReal_def, hνTot, ENNReal.toReal_ofReal hM.le]
    exact (abs_add_le _ _).trans (by linarith only [hT1, hT2])
  rw [hSwap μ, hSwap ν]
  have hIntT (σ : Measure ℝ) [IsFiniteMeasure σ] :
      IntegrableOn (fun t : ℝ => ∫ x, ∫ y, g t x y ∂σ ∂σ) (Ioc (0 : ℝ) 1) volume := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have h3 : Integrable (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2.1 q.2.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (σ.prod σ)) :=
      (integrable_const φ.deriv2.norm0).mono' hgCont.aestronglyMeasurable
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)
    have hL := h3.integral_prod_left
    refine hL.congr (ae_of_all _ fun t => ?_)
    have hIntProd : Integrable (fun p : ℝ × ℝ => g t p.1 p.2) (σ.prod σ) :=
      (integrable_const φ.deriv2.norm0).mono'
        (hgCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgBnd _ _ _)
    exact integral_prod (fun p : ℝ × ℝ => g t p.1 p.2) hIntProd
  rw [← integral_sub (hIntT μ) (hIntT ν)]
  calc |∫ t in Ioc (0 : ℝ) 1, ((∫ x, ∫ y, g t x y ∂μ ∂μ) - (∫ x, ∫ y, g t x y ∂ν ∂ν))|
      ≤ ∫ t in Ioc (0 : ℝ) 1, |(∫ x, ∫ y, g t x y ∂μ ∂μ) - (∫ x, ∫ y, g t x y ∂ν ∂ν)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (Ioc (0 : ℝ) 1)) (fun t => (∫ x, ∫ y, g t x y ∂μ ∂μ) - (∫ x, ∫ y, g t x y ∂ν ∂ν))
    _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 * M * C_est * θ) :=
        setIntegral_mono_on ((hIntT μ).sub (hIntT ν)).abs (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hSliceBound
    _ = 2 * M * C_est * θ := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; ring

/-! ### Part 2: Spatial Mollification and Fourier `TrigPoly` Approximation -/

/-- Spatial 1D mollification of a space-time test function `φ` with kernel `symmMoll1D a ha`. -/
def spatialMollTest (φ : ℝ → ℝ → ℝ) (a : ℝ) (ha : 0 < a) (t x : ℝ) : ℝ :=
  ∫ y : ℝ, symmMoll1D a ha (x - y) * φ t y

private theorem contDiff_conv_symmMoll1D {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ∫ y : ℝ, symmMoll1D a ha (x - y) * f y) := by
  obtain ⟨hηCD, _, _, hηSupp, _, _, _⟩ := symmMoll1D_props ha
  have hηComp : HasCompactSupport (symmMoll1D a ha) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) fun s hs => by
      by_contra hnot; apply hs
      refine hηSupp s ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot; rw [le_abs]
      rcases hnot with h | h; exact Or.inr (by linarith); exact Or.inl h.le
  let mulCLM : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hEq : (fun x : ℝ => ∫ y : ℝ, symmMoll1D a ha (x - y) * f y) =
      MeasureTheory.convolution f (symmMoll1D a ha) mulCLM volume := by
    funext x; rw [convolution_def]
    congr 1; funext y; change symmMoll1D a ha (x - y) * f y = f y * symmMoll1D a ha (x - y); ring
  rw [hEq]
  exact hηComp.contDiff_convolution_right mulCLM hf.locallyIntegrable hηCD

private theorem deriv_conv_symmMoll1D {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (hgSupp : ∀ s, a ≤ |s| → g s = 0) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∫ y : ℝ, g (z - y) * f y)
      (∫ y : ℝ, deriv g (x - y) * f y) x := by
  have hgComp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) fun s hs => by
      by_contra hnot; apply hs
      refine hgSupp s ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot; rw [le_abs]
      rcases hnot with h | h; exact Or.inr (by linarith); exact Or.inl h.le
  let mulCLM : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hEq : (fun z : ℝ => ∫ y : ℝ, g (z - y) * f y) =
      MeasureTheory.convolution f g mulCLM volume := by
    funext z; rw [convolution_def]
    congr 1; funext y; change g (z - y) * f y = f y * g (z - y); ring
  rw [hEq]
  have hFD := hgComp.hasFDerivAt_convolution_right (μ := volume) mulCLM hf.locallyIntegrable
    (hgCD.of_le (WithTop.coe_le_coe.mpr le_top)) x
  have hD := hFD.hasDerivAt
  convert hD using 1
  rw [convolution_precompR_apply mulCLM hf.locallyIntegrable (hgComp.fderiv ℝ)
    (hgCD.continuous_fderiv (by simp))]
  rw [convolution_def]
  congr 1; funext y
  change deriv g (x - y) * f y = f y * (fderiv ℝ g (x - y) 1)
  rw [fderiv_apply_one_eq_deriv, mul_comm]

private theorem iteratedDeriv_conv_symmMoll1D {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun z : ℝ => ∫ y : ℝ, symmMoll1D a ha (z - y) * f y) x =
        ∫ y : ℝ, iteratedDeriv k (symmMoll1D a ha) (x - y) * f y := by
  obtain ⟨hηCD, _, _, hηSupp, _, _, _⟩ := symmMoll1D_props ha
  have hSuppK : ∀ (k : ℕ) (s : ℝ), a ≤ |s| → iteratedDeriv k (symmMoll1D a ha) s = 0 := by
    intro k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hηSupp
    | succ k ih =>
      intro s hs
      rw [iteratedDeriv_succ]
      by_cases hStrict : a < |s|
      · exact deriv_eq_zero_of_supp (fun u hu => ih u hu.le) hStrict
      · -- At `|s| = a`, continuity of `iteratedDeriv (k + 1)` + vanishing for `|u| > a` forces 0!
        have hCont : Continuous (deriv (iteratedDeriv k (symmMoll1D a ha))) := by
          have hCD : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k (symmMoll1D a ha)) := by
            clear ih; induction k with
            | zero => simpa only [iteratedDeriv_zero] using hηCD
            | succ m ihm =>
              rw [iteratedDeriv_succ]
              exact contDiffOn_univ.mp (ihm.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
          exact hCD.continuous_deriv (WithTop.coe_le_coe.mpr le_top)
        have hSign : s = a ∨ s = -a := by
          have hEq : |s| = a := le_antisymm (le_of_not_gt hStrict) hs
          exact eq_or_eq_neg_of_abs_eq hEq
        rcases hSign with hs_eq | hs_eq
        · rw [hs_eq]
          have hTend : Tendsto (fun m : ℕ => a + 1 / ((m : ℝ) + 1)) atTop (𝓝 a) := by
            have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa only [add_zero] using tendsto_const_nhds.add h0
          have hZero : (fun m : ℕ => deriv (iteratedDeriv k (symmMoll1D a ha)) (a + 1 / ((m : ℝ) + 1))) =
              fun _ => (0 : ℝ) := funext fun m => by
            refine deriv_eq_zero_of_supp (fun u hu => ih u hu.le) ?_
            have hPos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            rw [abs_of_pos (by linarith)]; linarith
          have hLim := hCont.continuousAt.tendsto.comp hTend
          change Tendsto (fun m : ℕ => deriv (iteratedDeriv k (symmMoll1D a ha)) (a + 1 / ((m : ℝ) + 1))) atTop _ at hLim
          rw [hZero] at hLim
          exact tendsto_nhds_unique hLim tendsto_const_nhds
        · rw [hs_eq]
          have hTend : Tendsto (fun m : ℕ => -a - 1 / ((m : ℝ) + 1)) atTop (𝓝 (-a)) := by
            have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa only [sub_zero] using tendsto_const_nhds.sub h0
          have hZero : (fun m : ℕ => deriv (iteratedDeriv k (symmMoll1D a ha)) (-a - 1 / ((m : ℝ) + 1))) =
              fun _ => (0 : ℝ) := funext fun m => by
            refine deriv_eq_zero_of_supp (fun u hu => ih u hu.le) ?_
            have hPos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            rw [abs_of_neg (by linarith)]; linarith
          have hLim := hCont.continuousAt.tendsto.comp hTend
          change Tendsto (fun m : ℕ => deriv (iteratedDeriv k (symmMoll1D a ha)) (-a - 1 / ((m : ℝ) + 1))) atTop _ at hLim
          rw [hZero] at hLim
          exact tendsto_nhds_unique hLim tendsto_const_nhds
  have hCDK (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k (symmMoll1D a ha)) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hηCD
    | succ m ihm =>
      rw [iteratedDeriv_succ]
      exact contDiffOn_univ.mp (ihm.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  intro k
  induction k with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun z : ℝ => ∫ y : ℝ, symmMoll1D a ha (z - y) * f y) =
      fun z => ∫ y : ℝ, iteratedDeriv k (symmMoll1D a ha) (z - y) * f y from funext ih]
    have hD := deriv_conv_symmMoll1D ha hf (hCDK k) (hSuppK k) x
    rw [hD.deriv]
    congr 1; funext y; rw [iteratedDeriv_succ]

/-- Properties of `spatialMollTest φ a ha`: preserves support (expanded by `a`),
computes `∂_x`, `∂_xx`, `∂_t` via convolution, gives `ContDiff ℝ ⊤` in space for both `φ_a` and `∂_t φ_a`,
and yields uniform derivative bounds on `[0, 1] × ℝ`. -/
theorem spatialMollTest_props {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) {a : ℝ} (ha : 0 < a) :
    let ψ := spatialMollTest φ a ha
    (∀ t x, hφ.R + a < |x| → ψ t x = 0) ∧
    (∀ t, ContDiff ℝ (⊤ : ℕ∞) (ψ t)) ∧
    (∀ t x, deriv (ψ t) x = ∫ u : ℝ, symmMoll1D a ha u * deriv (φ t) (x - u)) ∧
    (∀ t x, deriv (deriv (ψ t)) x = ∫ u : ℝ, symmMoll1D a ha u * deriv (deriv (φ t)) (x - u)) ∧
    (∀ t x, HasDerivAt (fun s => ψ s x) (∫ y : ℝ, symmMoll1D a ha (x - y) * deriv (fun s => φ s y) t) t) ∧
    (∀ t, ContDiff ℝ (⊤ : ℕ∞) (fun x => deriv (fun s => ψ s x) t)) ∧
    (∀ t x, hφ.R + a < |x| → deriv (fun s => ψ s x) t = 0) ∧
    (∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      |deriv (deriv (ψ t)) x| ≤ C ∧
      |deriv (deriv (deriv (ψ t))) x| ≤ C ∧
      |iteratedDeriv 4 (ψ t) x| ≤ C ∧
      |deriv (deriv (fun y => deriv (fun s => ψ s y) t)) x| ≤ C) := by
  intro ψ
  obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props ha
  have hηInt : Integrable (symmMoll1D a ha) volume :=
    integrable_of_continuous_supp ha.le hηCD.continuous fun s hs => hηSupp s hs.le
  obtain ⟨Bφ, hBφ0, hBφ⟩ := hφ.uniform_bounds
  have hSupp : ∀ t x, hφ.R + a < |x| → ψ t x = 0 := fun t x hx => by
    dsimp only [ψ, spatialMollTest]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases hxy : |x - y| < a
    · have hy : hφ.R < |y| := by have := abs_sub_abs_le_abs_sub x y; linarith
      rw [hφ.supp t y hy, mul_zero]; rfl
    · rw [hηSupp (x - y) (le_of_not_gt hxy), zero_mul]; rfl
  have hCD (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ψ t) :=
    contDiff_conv_symmMoll1D ha (hφ.hCont0.comp (continuous_const.prodMk continuous_id))
  have hChange (F : ℝ → ℝ) (x : ℝ) :
      (∫ y : ℝ, symmMoll1D a ha (x - y) * F y) = ∫ u : ℝ, symmMoll1D a ha u * F (x - u) := by
    have h1 := integral_sub_left_eq_self (fun u : ℝ => symmMoll1D a ha (x - u) * F u) volume x
    convert h1.symm using 1
    congr 1; funext u; rw [sub_sub_cancel]
  -- Spatial derivatives via dominated differentiation of `∫ u, η_a(u) * F(x - u)`
  have hDerivShift {F F' : ℝ → ℝ} (hF : ∀ z, HasDerivAt F (F' z) z) (hF'Cont : Continuous F')
      (hFSupp : ∀ z, hφ.R < |z| → F z = 0) (hF'Supp : ∀ z, hφ.R < |z| → F' z = 0) (x : ℝ) :
      HasDerivAt (fun z : ℝ => ∫ u : ℝ, symmMoll1D a ha u * F (z - u))
        (∫ u : ℝ, symmMoll1D a ha u * F' (x - u)) x := by
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'Cont.continuousOn (s := Icc (-hφ.R) hφ.R)
    have hF'Bnd (z : ℝ) : |F' z| ≤ max M0 0 := by
      by_cases hz : |z| ≤ hφ.R
      · have h1 := (hM0 z (abs_le.mp hz)).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at h1
      · rw [hF'Supp z (lt_of_not_ge hz), abs_zero]; exact le_max_right _ _
    have hFCont : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hFCont.continuousOn (s := Icc (-hφ.R) hφ.R)
    have hFBnd (z : ℝ) : |F z| ≤ max M1 0 := by
      by_cases hz : |z| ≤ hφ.R
      · have h1 := (hM1 z (abs_le.mp hz)).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at h1
      · rw [hFSupp z (lt_of_not_ge hz), abs_zero]; exact le_max_right _ _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x zero_lt_one) (F := fun z u => symmMoll1D a ha u * F (z - u))
      (F' := fun z u => symmMoll1D a ha u * F' (z - u))
      (bound := fun u => symmMoll1D a ha u * max M0 0)
      (Eventually.of_forall fun z => (hηCD.continuous.mul (hFCont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      ((hηInt.mul_const (max M1 0)).mono' (hηCD.continuous.mul (hFCont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN u)]; exact mul_le_mul_of_nonneg_left (hFBnd _) (hηNN u)))
      (hηCD.continuous.mul (hF'Cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun u z _ => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN u)]; exact mul_le_mul_of_nonneg_left (hF'Bnd _) (hηNN u))
      (hηInt.mul_const (max M0 0))
      (ae_of_all _ fun u z _ => by
        have hLin : HasDerivAt (fun w => w - u) 1 z := (hasDerivAt_id z).sub_const u
        simpa only [Function.comp_def, mul_one] using! ((hF (z - u)).comp z hLin).const_mul (symmMoll1D a ha u))).2
  have hD1 (t x : ℝ) : deriv (ψ t) x = ∫ u : ℝ, symmMoll1D a ha u * deriv (φ t) (x - u) := by
    have hEq : ψ t = fun z => ∫ u : ℝ, symmMoll1D a ha u * φ t (z - u) := funext fun z => hChange (φ t) z
    rw [hEq]
    refine (hDerivShift (fun z => ((hφ.hSpaceCD t).differentiable (by norm_num) z).hasDerivAt)
      (hφ.hCont1.comp (continuous_const.prodMk continuous_id)) (hφ.supp t) (hφ.deriv_supp.1 t) x).deriv
  have hD2 (t x : ℝ) : deriv (deriv (ψ t)) x = ∫ u : ℝ, symmMoll1D a ha u * deriv (deriv (φ t)) (x - u) := by
    have hEq : deriv (ψ t) = fun z => ∫ u : ℝ, symmMoll1D a ha u * deriv (φ t) (z - u) := funext fun z => hD1 t z
    rw [hEq]
    have hDiff1 : Differentiable ℝ (deriv (φ t)) :=
      (contDiffOn_univ.mp ((hφ.hSpaceCD t).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))).differentiable (by norm_num)
    refine (hDerivShift (fun z => (hDiff1 z).hasDerivAt)
      (hφ.hCont2.comp (continuous_const.prodMk continuous_id)) (hφ.deriv_supp.1 t) (hφ.deriv_supp.2.1 t) x).deriv
  -- Time derivative via dominated differentiation
  have hDt (t x : ℝ) : HasDerivAt (fun s => ψ s x)
      (∫ y : ℝ, symmMoll1D a ha (x - y) * deriv (fun s => φ s y) t) t := by
    let K_box : Set (ℝ × ℝ) := Icc (t - 1) (t + 1) ×ˢ Icc (-hφ.R) hφ.R
    have hK_box : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B0, hB0⟩ := hK_box.exists_bound_of_continuousOn hφ.hCont0.continuousOn
    obtain ⟨BT, hBT⟩ := hK_box.exists_bound_of_continuousOn hφ.hContT.continuousOn
    have hBnd0 (y : ℝ) : |φ t y| ≤ max B0 0 := by
      by_cases hy : |y| ≤ hφ.R
      · have h1 := (hB0 (t, y) ⟨⟨by linarith, by linarith⟩, abs_le.mp hy⟩).trans (le_max_left _ 0)
        rwa [Real.norm_eq_abs] at h1
      · rw [hφ.supp t y (lt_of_not_ge hy), abs_zero]; exact le_max_right _ _
    have hBndT (s : ℝ) (hs : s ∈ Metric.ball t 1) (y : ℝ) : |deriv (fun r => φ r y) s| ≤ max BT 0 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hsI : s ∈ Icc (t - 1) (t + 1) := by have := abs_lt.mp hs; exact ⟨by linarith, by linarith⟩
      by_cases hy : |y| ≤ hφ.R
      · have h1 := (hBT (s, y) ⟨hsI, abs_le.mp hy⟩).trans (le_max_left _ 0)
        rwa [Real.norm_eq_abs] at h1
      · rw [hφ.deriv_supp.2.2.1 s y (lt_of_not_ge hy), abs_zero]; exact le_max_right _ _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t zero_lt_one) (F := fun s y => symmMoll1D a ha (x - y) * φ s y)
      (F' := fun s y => symmMoll1D a ha (x - y) * deriv (fun r => φ r y) s)
      (bound := fun y => symmMoll1D a ha (x - y) * max BT 0)
      (Eventually.of_forall fun s => ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul
        (hφ.hCont0.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (((hηInt.comp_sub_left x).mul_const (max B0 0)).mono'
        ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul
          (hφ.hCont0.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN _)]; exact mul_le_mul_of_nonneg_left (hBnd0 y) (hηNN _)))
      ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul
        (hφ.hContT.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun y s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN _)]
        exact mul_le_mul_of_nonneg_left (hBndT s hs y) (hηNN _))
      ((hηInt.comp_sub_left x).mul_const (max BT 0))
      (ae_of_all _ fun y s _ => ((hφ.hTimeCD y).differentiable (by norm_num) s).hasDerivAt.const_mul _)).2
  have hDtEq (t : ℝ) : (fun x : ℝ => deriv (fun s => ψ s x) t) =
      fun x => ∫ y : ℝ, symmMoll1D a ha (x - y) * deriv (fun s => φ s y) t :=
    funext fun x => (hDt t x).deriv
  have hDtCD (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x => deriv (fun s => ψ s x) t) := by
    rw [hDtEq t]
    exact contDiff_conv_symmMoll1D ha (hφ.hContT.comp (continuous_const.prodMk continuous_id))
  have hDtSupp (t x : ℝ) (hx : hφ.R + a < |x|) : deriv (fun s => ψ s x) t = 0 := by
    have hEq : (fun s => ψ s x) = fun _ => (0 : ℝ) := funext fun s => hSupp s x hx
    rw [hEq, deriv_const]
  -- Uniform spatial derivative bounds for `k = 2, 3, 4` on `ψ t` and `k = 2` on `∂_t ψ t`
  have hCDK (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k (symmMoll1D a ha)) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hηCD
    | succ m ihm =>
      rw [iteratedDeriv_succ]
      exact contDiffOn_univ.mp (ihm.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hSuppK (k : ℕ) (s : ℝ) (hs : a < |s|) : iteratedDeriv k (symmMoll1D a ha) s = 0 := by
    have hEv : symmMoll1D a ha =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with u hu
      exact hηSupp u hu.le
    rw [hEv.iteratedDeriv_eq k]
    have hZ : ∀ m : ℕ, iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := fun m => by
      induction m with
      | zero => rfl
      | succ r ihr => rw [iteratedDeriv_succ, ihr]; funext _; exact deriv_const _ _
    rw [hZ k]
  have hIntK (k : ℕ) : Integrable (fun s : ℝ => |iteratedDeriv k (symmMoll1D a ha) s|) volume :=
    (integrable_of_continuous_supp ha.le (hCDK k).continuous (hSuppK k)).abs
  let M_k (k : ℕ) : ℝ := ∫ s : ℝ, |iteratedDeriv k (symmMoll1D a ha) s|
  have hMkNN (k : ℕ) : 0 ≤ M_k k := integral_nonneg fun _ => abs_nonneg _
  have hConvBound {F : ℝ → ℝ} (hFC : Continuous F) (hFB : ∀ y, |F y| ≤ Bφ) (k : ℕ) (x : ℝ) :
      |iteratedDeriv k (fun z : ℝ => ∫ y : ℝ, symmMoll1D a ha (z - y) * F y) x| ≤ M_k k * Bφ := by
    rw [iteratedDeriv_conv_symmMoll1D ha hFC k x]
    have hInt : Integrable (fun y : ℝ => iteratedDeriv k (symmMoll1D a ha) (x - y) * F y) volume := by
      refine ((hIntK k).comp_sub_left x |>.mul_const Bφ).mono'
        (((hCDK k).continuous.comp (continuous_const.sub continuous_id)).mul hFC).aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hFB y) (abs_nonneg _))
    calc |∫ y : ℝ, iteratedDeriv k (symmMoll1D a ha) (x - y) * F y|
        ≤ ∫ y : ℝ, |iteratedDeriv k (symmMoll1D a ha) (x - y) * F y| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y => iteratedDeriv k (symmMoll1D a ha) (x - y) * F y)
      _ ≤ ∫ y : ℝ, |iteratedDeriv k (symmMoll1D a ha) (x - y)| * Bφ :=
          integral_mono hInt.abs (((hIntK k).comp_sub_left x).mul_const Bφ) fun y => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hFB y) (abs_nonneg _)
      _ = M_k k * Bφ := by
          rw [integral_mul_const, integral_sub_left_eq_self (fun s => |iteratedDeriv k (symmMoll1D a ha) s|) volume x]
  let C_bnd : ℝ := (max (M_k 2) (max (M_k 3) (M_k 4))) * Bφ
  refine ⟨hSupp, hCD, hD1, hD2, hDt, hDtCD, hDtSupp, C_bnd,
    mul_nonneg ((hMkNN 2).trans (le_max_left _ _)) hBφ0, fun t ht x => ?_⟩
  have hC0 : Continuous (φ t) := hφ.hCont0.comp (continuous_const.prodMk continuous_id)
  have hCT : Continuous (fun y => deriv (fun s => φ s y) t) := hφ.hContT.comp (continuous_const.prodMk continuous_id)
  have h2 := hConvBound hC0 (fun y => (hBφ t ht y).1) 2 x
  have h3 := hConvBound hC0 (fun y => (hBφ t ht y).1) 3 x
  have h4 := hConvBound hC0 (fun y => (hBφ t ht y).1) 4 x
  have h2T := hConvBound hCT (fun y => (hBφ t ht y).2.2.2.1) 2 x
  have hEq2 : deriv (deriv (ψ t)) x = iteratedDeriv 2 (ψ t) x := by simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hEq3 : deriv (deriv (deriv (ψ t))) x = iteratedDeriv 3 (ψ t) x := by simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hEq2T : deriv (deriv (fun y => deriv (fun s => ψ s y) t)) x =
      iteratedDeriv 2 (fun z => ∫ y : ℝ, symmMoll1D a ha (z - y) * deriv (fun s => φ s y) t) x := by
    rw [hDtEq t]; simp [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hEq2, hEq3, hEq2T]
  exact ⟨h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hBφ0),
    h3.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hBφ0),
    h4.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hBφ0),
    h2T.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hBφ0)⟩

/-- Joint continuity of 1D spatial convolution `(t, x) ↦ ∫ u, symmMoll1D a ha u * F t (x - u)` for
continuous compactly-supported-in-space `F`. -/
private theorem continuous_spatialMoll_conv {a R : ℝ} (ha : 0 < a) {F : ℝ → ℝ → ℝ}
    (hFC : Continuous (Function.uncurry F)) (hFSupp : ∀ t x, R < |x| → F t x = 0) :
    Continuous (fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * F p.1 (p.2 - u)) := by
  obtain ⟨hηCD, hηNN, _, hηSupp, _, _, _⟩ := symmMoll1D_props ha
  have hηInt : Integrable (symmMoll1D a ha) volume :=
    integrable_of_continuous_supp ha.le hηCD.continuous fun s hs => hηSupp s hs.le
  rw [continuous_iff_continuousAt]
  intro p₀
  let K_loc : Set (ℝ × ℝ) := Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (-R) R
  obtain ⟨B_loc, hBloc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFC.continuousOn (s := K_loc)
  refine continuousAt_of_dominated (μ := volume)
    (F := fun (p : ℝ × ℝ) (u : ℝ) => symmMoll1D a ha u * F p.1 (p.2 - u))
    (bound := fun u => symmMoll1D a ha u * max B_loc 0)
    (Eventually.of_forall fun p => (hηCD.continuous.mul
      (hFC.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    ?_ (hηInt.mul_const _)
    (ae_of_all _ fun u => (continuous_const.mul
      (hFC.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))).continuousAt)
  filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
  refine ae_of_all _ fun u => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN u)]
  have ht1 : |p.1 - p₀.1| < 1 := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hp)
  have htI : p.1 ∈ Icc (p₀.1 - 1) (p₀.1 + 1) := by have := abs_lt.mp ht1; exact ⟨by linarith, by linarith⟩
  by_cases hpu : |p.2 - u| ≤ R
  · have h1 := (hBloc (p.1, p.2 - u) ⟨htI, abs_le.mp hpu⟩).trans (le_max_left _ 0); rw [Real.norm_eq_abs] at h1
    exact mul_le_mul_of_nonneg_left h1 (hηNN u)
  · rw [hFSupp p.1 (p.2 - u) (lt_of_not_ge hpu), abs_zero]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hηNN u)

private theorem list_sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

set_option maxHeartbeats 3600000 in
/-- For any `SmoothCompactTest φ` and `TallBridgeRegularLimit L G H ν`, small spatial mollification
`spatialMollTest φ a ha` approximates `matytsinDualJ ν φ` within any `ε > 0`. -/
theorem exists_spatialMoll_matytsinDualJ_close {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℝ) (ha : 0 < a), a < 1 ∧
      |matytsinDualJ ν (spatialMollTest φ a ha) - matytsinDualJ ν φ| ≤ ε := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨Bφ, hBφ0, hBφ⟩ := hφ.uniform_bounds
  have hRPos : 0 < hφ.R := hφ.hR
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(hφ.R + 2)) (hφ.R + 2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let η : ℝ := min 1 (ε / (6 * (M + 1) * (M + Bφ + 1)))
  have hηPos : 0 < η := lt_min zero_lt_one (by positivity)
  have hηLe1 : η ≤ 1 := min_le_left _ _
  have hηBound : η ≤ ε / (6 * (M + 1) * (M + Bφ + 1)) := min_le_right _ _
  -- Uniform continuity of `φ`, `φ_x`, `φ_xx`, `φ_t` on `K`
  obtain ⟨δ0, hδ0, hUC0⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hφ.hCont0.continuousOn) η hηPos
  obtain ⟨δ1, hδ1, hUC1⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hφ.hCont1.continuousOn) η hηPos
  obtain ⟨δ2, hδ2, hUC2⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hφ.hCont2.continuousOn) η hηPos
  obtain ⟨δT, hδT, hUCT⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hφ.hContT.continuousOn) η hηPos
  let a : ℝ := min (1 / 2) (min (min δ0 δ1) (min δ2 δT) / 2)
  have ha : 0 < a := lt_min (by norm_num) (half_pos (lt_min (lt_min hδ0 hδ1) (lt_min hδ2 hδT)))
  have ha1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have haδ0 : a < δ0 := (min_le_right _ _).trans_lt ((half_lt_self (lt_min (lt_min hδ0 hδ1) (lt_min hδ2 hδT))).trans_le
    ((min_le_left _ _).trans (min_le_left _ _)))
  have haδ1 : a < δ1 := (min_le_right _ _).trans_lt ((half_lt_self (lt_min (lt_min hδ0 hδ1) (lt_min hδ2 hδT))).trans_le
    ((min_le_left _ _).trans (min_le_right _ _)))
  have haδ2 : a < δ2 := (min_le_right _ _).trans_lt ((half_lt_self (lt_min (lt_min hδ0 hδ1) (lt_min hδ2 hδT))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _)))
  have haδT : a < δT := (min_le_right _ _).trans_lt ((half_lt_self (lt_min (lt_min hδ0 hδ1) (lt_min hδ2 hδT))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props ha
  have hηInt : Integrable (symmMoll1D a ha) volume :=
    integrable_of_continuous_supp ha.le hηCD.continuous fun s hs => hηSupp s hs.le
  -- Helper: uniform `η`-approximation of `F t x` by `∫ u, η_a(u) * F t (x - u)` for `t ∈ [0, 1]`
  have hUnifMoll {F : ℝ → ℝ → ℝ} (hFC : Continuous (Function.uncurry F))
      (hFSupp : ∀ t x, hφ.R < |x| → F t x = 0)
      {δ : ℝ} (haδ : a < δ)
      (hUC : ∀ p ∈ K, ∀ q ∈ K, dist p q < δ → dist (Function.uncurry F p) (Function.uncurry F q) < η)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      |(∫ u : ℝ, symmMoll1D a ha u * F t (x - u)) - F t x| ≤ η := by
    have hFSl : Continuous (F t) := hFC.comp (continuous_const.prodMk continuous_id)
    obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hFSl.continuousOn (s := Icc (-hφ.R) hφ.R)
    have hFB (z : ℝ) : |F t z| ≤ max MF 0 := by
      by_cases hz : |z| ≤ hφ.R
      · have h1 := (hMF z (abs_le.mp hz)).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at h1
      · rw [hFSupp t z (lt_of_not_ge hz), abs_zero]; exact le_max_right _ _
    have hIntF : Integrable (fun u : ℝ => symmMoll1D a ha u * F t (x - u)) volume :=
      (hηInt.mul_const (max MF 0)).mono'
        (hηCD.continuous.mul (hFSl.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN u)]; exact mul_le_mul_of_nonneg_left (hFB _) (hηNN u))
    have hSub : (∫ u : ℝ, symmMoll1D a ha u * F t (x - u)) - F t x =
        ∫ u : ℝ, symmMoll1D a ha u * (F t (x - u) - F t x) := by
      have hC : F t x = ∫ u : ℝ, symmMoll1D a ha u * F t x := by rw [integral_mul_const, hηInt1, one_mul]
      conv_lhs => rw [hC]
      rw [← integral_sub hIntF (hηInt.mul_const _)]
      congr 1; funext u; ring
    rw [hSub]
    have hIntD : Integrable (fun u : ℝ => symmMoll1D a ha u * (F t (x - u) - F t x)) volume := by
      have hEq : (fun u => symmMoll1D a ha u * (F t (x - u) - F t x)) =
          fun u => symmMoll1D a ha u * F t (x - u) - symmMoll1D a ha u * F t x := funext fun _ => by ring
      rw [hEq]; exact hIntF.sub (hηInt.mul_const _)
    calc |∫ u : ℝ, symmMoll1D a ha u * (F t (x - u) - F t x)|
        ≤ ∫ u : ℝ, |symmMoll1D a ha u * (F t (x - u) - F t x)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun u => symmMoll1D a ha u * (F t (x - u) - F t x))
      _ ≤ ∫ u : ℝ, symmMoll1D a ha u * η := by
          refine integral_mono hIntD.abs (hηInt.mul_const η) fun u => ?_
          rw [abs_mul, abs_of_nonneg (hηNN u)]
          by_cases hu : |u| < a
          · by_cases hx : |x| ≤ hφ.R + 1
            · have hp : (t, x - u) ∈ K := ⟨ht, abs_le.mp ((abs_sub x u).trans (by linarith))⟩
              have hq : (t, x) ∈ K := ⟨ht, abs_le.mp (by linarith)⟩
              have hDist : dist (t, x - u) (t, x) < δ := by
                rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq]
                simpa only [sub_sub_cancel_left, abs_neg] using hu.trans haδ
              have hCl := hUC _ hp _ hq hDist
              rw [Real.dist_eq] at hCl
              exact mul_le_mul_of_nonneg_left hCl.le (hηNN u)
            · have hxGt : hφ.R + 1 < |x| := lt_of_not_ge hx
              have hxuGt : hφ.R < |x - u| := by have := abs_sub_abs_le_abs_sub x u; linarith
              rw [hFSupp t (x - u) hxuGt, hFSupp t x (by linarith), sub_self, abs_zero]
              exact mul_le_mul_of_nonneg_left hηPos.le (hηNN u)
          · rw [hηSupp u (le_of_not_gt hu), zero_mul, zero_mul]
      _ = η := by rw [integral_mul_const, hηInt1, one_mul]
  let ψ := spatialMollTest φ a ha
  obtain ⟨hψSupp, hψCD, hψD1, hψD2, hψDt, _, _, _⟩ := spatialMollTest_props hφ ha
  have hChange (F : ℝ → ℝ) (x : ℝ) :
      (∫ y : ℝ, symmMoll1D a ha (x - y) * F y) = ∫ u : ℝ, symmMoll1D a ha u * F (x - u) := by
    have h1 := integral_sub_left_eq_self (fun u : ℝ => symmMoll1D a ha (x - u) * F u) volume x
    convert h1.symm using 1; congr 1; funext u; rw [sub_sub_cancel]
  have hClose0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |ψ t x - φ t x| ≤ η := by
    dsimp only [ψ, spatialMollTest]; rw [hChange]
    exact hUnifMoll hφ.hCont0 hφ.supp haδ0 hUC0 t ht x
  have hClose1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |deriv (ψ t) x - deriv (φ t) x| ≤ η := by
    rw [hψD1]; exact hUnifMoll hφ.hCont1 hφ.deriv_supp.1 haδ1 hUC1 t ht x
  have hClose2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |deriv (deriv (ψ t)) x - deriv (deriv (φ t)) x| ≤ η := by
    rw [hψD2]; exact hUnifMoll hφ.hCont2 hφ.deriv_supp.2.1 haδ2 hUC2 t ht x
  have hCloseT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      |deriv (fun s => ψ s x) t - deriv (fun s => φ s x) t| ≤ η := by
    rw [(hψDt t x).deriv, hChange]
    exact hUnifMoll hφ.hContT hφ.deriv_supp.2.2.1 haδT hUCT t ht x
  have hCloseDD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
      |divDiffSpatial ψ t x y - divDiffSpatial φ t x y| ≤ η := by
    rw [divDiffSpatial_eq_integral ((hψCD t).of_le (WithTop.coe_le_coe.mpr le_top)),
      divDiffSpatial_eq_integral ((hφ.hSpaceCD t).of_le (by norm_num))]
    have hCont1 : Continuous (fun θ : ℝ => deriv (deriv (ψ t)) (y + θ * (x - y))) :=
      (((hψCD t).continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr le_top)).comp
        ((continuous_const (y := y)).add (continuous_id.mul (continuous_const (y := x - y))))).congr
        fun θ => by simp [iteratedDeriv_succ, iteratedDeriv_zero]; rfl
    have hInt1 : IntervalIntegrable (fun θ => deriv (deriv (ψ t)) (y + θ * (x - y))) volume 0 1 :=
      hCont1.intervalIntegrable 0 1
    have hInt2 : IntervalIntegrable (fun θ => deriv (deriv (φ t)) (y + θ * (x - y))) volume 0 1 :=
      ((hφ.hCont2.comp (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hInt1 hInt2]
    calc |∫ θ in (0 : ℝ)..1, (deriv (deriv (ψ t)) (y + θ * (x - y)) - deriv (deriv (φ t)) (y + θ * (x - y)))|
        ≤ ∫ θ in (0 : ℝ)..1, |deriv (deriv (ψ t)) (y + θ * (x - y)) - deriv (deriv (φ t)) (y + θ * (x - y))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, η :=
          intervalIntegral.integral_mono_on zero_le_one (hInt1.sub hInt2).abs intervalIntegrable_const
            fun θ _ => hClose2 t ht _
      _ = η := by simp
  have hCloseSq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      |(deriv (ψ t) x) ^ 2 - (deriv (φ t) x) ^ 2| ≤ (2 * Bφ + η) * η := by
    have hEq : (deriv (ψ t) x) ^ 2 - (deriv (φ t) x) ^ 2 =
        (deriv (ψ t) x + deriv (φ t) x) * (deriv (ψ t) x - deriv (φ t) x) := by ring
    rw [hEq, abs_mul]
    have hSum : |deriv (ψ t) x + deriv (φ t) x| ≤ 2 * Bφ + η := by
      have h1 : |deriv (ψ t) x| ≤ Bφ + η := by
        have := abs_sub_abs_le_abs_sub (deriv (ψ t) x) (deriv (φ t) x)
        linarith [(hBφ t ht x).2.1, hClose1 t ht x]
      exact (abs_add_le _ _).trans (by linarith [(hBφ t ht x).2.1])
    exact mul_le_mul hSum (hClose1 t ht x) (abs_nonneg _) (by linarith)
  -- Compare each of the 5 terms in `matytsinDualJ ν ψ - matytsinDualJ ν φ`
  have hFin (u : UnitTime) : IsFiniteMeasure (ν u) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
  have hTotR (u : UnitTime) : (ν u).real univ = M := by
    rw [measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
  have hSliceBnd {f₁ f₂ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (u : UnitTime)
      (hf₁ : Integrable f₁ (ν u)) (hf₂ : Integrable f₂ (ν u)) (hPt : ∀ x, |f₁ x - f₂ x| ≤ C) :
      |(∫ x, f₁ x ∂ν u) - (∫ x, f₂ x ∂ν u)| ≤ M * C := by
    haveI := hFin u
    rw [← integral_sub hf₁ hf₂]
    calc |∫ x, (f₁ x - f₂ x) ∂ν u|
        ≤ ∫ x, |f₁ x - f₂ x| ∂ν u := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν u) (fun x => f₁ x - f₂ x)
      _ ≤ ∫ _, C ∂ν u := integral_mono (hf₁.sub hf₂).abs (integrable_const C) hPt
      _ = M * C := by rw [integral_const, smul_eq_mul, hTotR u]
  have hContBnd {f : ℝ → ℝ} (hC : Continuous f) (hB : ∃ B, ∀ x, |f x| ≤ B) (u : UnitTime) :
      Integrable f (ν u) := by
    haveI := hFin u
    obtain ⟨B, hB⟩ := hB
    exact (integrable_const (max B 0)).mono' hC.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB x).trans (le_max_left _ 0))
  have hE1 : |(∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, φ 1 x ∂ν unitTimeOne)| ≤ M * η :=
    hSliceBnd hηPos.le unitTimeOne
      (hContBnd (hψCD 1).continuous ⟨Bφ + η, fun x => by
        have := abs_sub_abs_le_abs_sub (ψ 1 x) (φ 1 x); linarith [(hBφ 1 ⟨zero_le_one, le_rfl⟩ x).1, hClose0 1 ⟨zero_le_one, le_rfl⟩ x]⟩ _)
      (hContBnd (hφ.hCont0.comp (continuous_const.prodMk continuous_id)) ⟨Bφ, fun x => (hBφ 1 ⟨zero_le_one, le_rfl⟩ x).1⟩ _)
      (hClose0 1 ⟨zero_le_one, le_rfl⟩)
  have hE0 : |(∫ x, ψ 0 x ∂ν unitTimeZero) - (∫ x, φ 0 x ∂ν unitTimeZero)| ≤ M * η :=
    hSliceBnd hηPos.le unitTimeZero
      (hContBnd (hψCD 0).continuous ⟨Bφ + η, fun x => by
        have := abs_sub_abs_le_abs_sub (ψ 0 x) (φ 0 x); linarith [(hBφ 0 ⟨le_rfl, zero_le_one⟩ x).1, hClose0 0 ⟨le_rfl, zero_le_one⟩ x]⟩ _)
      (hContBnd (hφ.hCont0.comp (continuous_const.prodMk continuous_id)) ⟨Bφ, fun x => (hBφ 0 ⟨le_rfl, zero_le_one⟩ x).1⟩ _)
      (hClose0 0 ⟨le_rfl, zero_le_one⟩)
  -- Continuity in `t` of the 3 time integrands for `ψ`
  have hψContT : Continuous (Function.uncurry fun t x => deriv (fun s => ψ s x) t) := by
    have hEq : Function.uncurry (fun t x => deriv (fun s => ψ s x) t) =
        fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * deriv (fun s => φ s (p.2 - u)) p.1 := by
      funext ⟨t, x⟩; change deriv (fun s => ψ s x) t = _; rw [(hψDt t x).deriv, hChange]
    rw [hEq]
    exact continuous_spatialMoll_conv (F := fun t x => deriv (fun s => φ s x) t)
      ha hφ.hContT hφ.deriv_supp.2.2.1
  have hψCont1 : Continuous (Function.uncurry fun t => deriv (ψ t)) := by
    have hEq : Function.uncurry (fun t => deriv (ψ t)) =
        fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * deriv (φ p.1) (p.2 - u) :=
      funext fun ⟨t, x⟩ => hψD1 t x
    rw [hEq]
    exact continuous_spatialMoll_conv (F := fun t x => deriv (φ t) x) ha hφ.hCont1 hφ.deriv_supp.1
  have hψCont2 : Continuous (Function.uncurry fun t => deriv (deriv (ψ t))) := by
    have hEq : Function.uncurry (fun t => deriv (deriv (ψ t))) =
        fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * deriv (deriv (φ p.1)) (p.2 - u) :=
      funext fun ⟨t, x⟩ => hψD2 t x
    rw [hEq]
    exact continuous_spatialMoll_conv (F := fun t x => deriv (deriv (φ t)) x) ha hφ.hCont2 hφ.deriv_supp.2.1
  have hψContDD : Continuous (fun p : ℝ × (ℝ × ℝ) => divDiffSpatial ψ p.1 p.2.1 p.2.2) := by
    have hEq : (fun p : ℝ × (ℝ × ℝ) => divDiffSpatial ψ p.1 p.2.1 p.2.2) =
        fun p => ∫ θ in Ioc (0 : ℝ) 1, deriv (deriv (ψ p.1)) (p.2.2 + θ * (p.2.1 - p.2.2)) := funext fun ⟨t, x, y⟩ => by
      rw [divDiffSpatial_eq_integral ((hψCD t).of_le (WithTop.coe_le_coe.mpr le_top)), intervalIntegral.integral_of_le zero_le_one]
    rw [hEq, continuous_iff_continuousAt]
    intro p₀
    let K_loc : Set (ℝ × ℝ) := Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (-(hφ.R + a)) (hφ.R + a)
    obtain ⟨B_loc, hBloc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hψCont2.continuousOn (s := K_loc)
    refine continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun (p : ℝ × (ℝ × ℝ)) (θ : ℝ) => deriv (deriv (ψ p.1)) (p.2.2 + θ * (p.2.1 - p.2.2)))
      (bound := fun _ => max B_loc 0)
      (Eventually.of_forall fun p => (hψCont2.comp (continuous_const.prodMk
        (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable)
      ?_ (integrable_const _)
      (ae_of_all _ fun θ => (hψCont2.comp (continuous_fst.prodMk
        ((continuous_snd.comp continuous_snd).add
          (continuous_const.mul ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))))).continuousAt)
    filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    refine ae_of_all _ fun θ => ?_
    have ht1 : |p.1 - p₀.1| < 1 := (by simpa [Prod.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hp :
      |p.1 - p₀.1| < 1 ∧ |p.2.1 - p₀.2.1| < 1 ∧ |p.2.2 - p₀.2.2| < 1).1
    have htI : p.1 ∈ Icc (p₀.1 - 1) (p₀.1 + 1) := by have := abs_lt.mp ht1; exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs]
    let z := p.2.2 + θ * (p.2.1 - p.2.2)
    by_cases hz : |z| ≤ hφ.R + a
    · have h1 := (hBloc (p.1, z) ⟨htI, abs_le.mp hz⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at h1
    · have h0 : deriv (deriv (ψ p.1)) z = 0 := deriv_eq_zero_of_supp (fun w hw => deriv_eq_zero_of_supp (hψSupp p.1) hw) (lt_of_not_ge hz)
      rw [h0, abs_zero]; exact le_max_right _ _
  have hET : |(∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) -
      (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => φ s x) t ∂ν (clampUnitTime t))| ≤ M * η := by
    have hC1 := continuous_integral_of_regularLimit hL hReg (F := fun t x => deriv (fun s => ψ s x) t) hψContT
    have hC2 := continuous_integral_of_regularLimit hL hReg (F := fun t x => deriv (fun s => φ s x) t) hφ.hContT
    rw [← intervalIntegral.integral_sub (hC1.intervalIntegrable 0 1) (hC2.intervalIntegrable 0 1)]
    calc |∫ t in (0 : ℝ)..1, _|
        ≤ ∫ t in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M * η) :=
          intervalIntegral.integral_mono_on zero_le_one ((hC1.sub hC2).abs.intervalIntegrable 0 1) intervalIntegrable_const
            fun t ht => hSliceBnd hηPos.le (clampUnitTime t)
              (hContBnd (hψContT.comp (continuous_const.prodMk continuous_id)) ⟨Bφ + η, fun x => by
                dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]
                have := abs_sub_abs_le_abs_sub (deriv (fun s => ψ s x) t) (deriv (fun s => φ s x) t)
                linarith [(hBφ t ht x).2.2.2.1, hCloseT t ht x]⟩ _)
              (hContBnd (hφ.hContT.comp (continuous_const.prodMk continuous_id)) ⟨Bφ, fun x => (hBφ t ht x).2.2.2.1⟩ _)
              (hCloseT t ht)
      _ = M * η := by simp
  have hEDD : |(∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
      (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial φ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))| ≤ M ^ 2 * η := by
    have hC1 := continuous_double_integral_of_regularLimit hL hReg hψContDD
    have hC2 := continuous_double_integral_of_regularLimit hL hReg hφ.continuous_divDiffSpatial
    rw [← intervalIntegral.integral_sub (hC1.intervalIntegrable 0 1) (hC2.intervalIntegrable 0 1)]
    calc |∫ t in (0 : ℝ)..1, _|
        ≤ ∫ t in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M ^ 2 * η) := by
          refine intervalIntegral.integral_mono_on zero_le_one ((hC1.sub hC2).abs.intervalIntegrable 0 1) intervalIntegrable_const
            fun t ht => ?_
          haveI := hFin (clampUnitTime t)
          have hIntP1 : Integrable (fun p : ℝ × ℝ => divDiffSpatial ψ t p.1 p.2)
              ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) :=
            (integrable_const (Bφ + η)).mono'
              (hψContDD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
              (ae_of_all _ fun ⟨x, y⟩ => by
                rw [Real.norm_eq_abs]
                have h2B : |divDiffSpatial φ t x y| ≤ Bφ := by
                  rw [divDiffSpatial_eq_integral ((hφ.hSpaceCD t).of_le (by norm_num))]
                  calc |∫ θ in (0 : ℝ)..1, deriv (deriv (φ t)) (y + θ * (x - y))|
                      ≤ ∫ θ in (0 : ℝ)..1, |deriv (deriv (φ t)) (y + θ * (x - y))| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
                    _ ≤ ∫ _ in (0 : ℝ)..1, Bφ := intervalIntegral.integral_mono_on zero_le_one
                        ((hφ.hCont2.comp (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const)))).abs.intervalIntegrable 0 1)
                        intervalIntegrable_const fun θ _ => (hBφ t ht _).2.2.1
                    _ = Bφ := by simp
                have := abs_sub_abs_le_abs_sub (divDiffSpatial ψ t x y) (divDiffSpatial φ t x y)
                linarith [hCloseDD t ht x y])
          have hIntP2 : Integrable (fun p : ℝ × ℝ => divDiffSpatial φ t p.1 p.2)
              ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) :=
            (integrable_const Bφ).mono'
              (hφ.continuous_divDiffSpatial.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
              (ae_of_all _ fun ⟨x, y⟩ => by
                rw [Real.norm_eq_abs, divDiffSpatial_eq_integral ((hφ.hSpaceCD t).of_le (by norm_num))]
                calc |∫ θ in (0 : ℝ)..1, deriv (deriv (φ t)) (y + θ * (x - y))|
                    ≤ ∫ θ in (0 : ℝ)..1, |deriv (deriv (φ t)) (y + θ * (x - y))| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
                  _ ≤ ∫ _ in (0 : ℝ)..1, Bφ := intervalIntegral.integral_mono_on zero_le_one
                      ((hφ.hCont2.comp (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const)))).abs.intervalIntegrable 0 1)
                      intervalIntegrable_const fun θ _ => (hBφ t ht _).2.2.1
                  _ = Bφ := by simp)
          rw [← integral_prod _ hIntP1, ← integral_prod _ hIntP2, ← integral_sub hIntP1 hIntP2]
          calc |∫ p : ℝ × ℝ, (divDiffSpatial ψ t p.1 p.2 - divDiffSpatial φ t p.1 p.2) ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t))|
              ≤ ∫ p : ℝ × ℝ, |divDiffSpatial ψ t p.1 p.2 - divDiffSpatial φ t p.1 p.2| ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t)) := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (μ := (ν (clampUnitTime t)).prod (ν (clampUnitTime t)))
                  (fun p : ℝ × ℝ => divDiffSpatial ψ t p.1 p.2 - divDiffSpatial φ t p.1 p.2)
            _ ≤ ∫ _, η ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t)) :=
                integral_mono (hIntP1.sub hIntP2).abs (integrable_const η) fun ⟨x, y⟩ => hCloseDD t ht x y
            _ = M ^ 2 * η := by
                rw [integral_const, smul_eq_mul, measureReal_def, ← Set.univ_prod_univ,
                  Measure.prod_prod, hReg.total, ← ENNReal.ofReal_mul hM0.le,
                  ENNReal.toReal_ofReal (mul_nonneg hM0.le hM0.le), sq]
      _ = M ^ 2 * η := by simp
  have hESq : |(∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t)) -
      (∫ t in (0 : ℝ)..1, ∫ x, (deriv (φ t) x) ^ 2 ∂ν (clampUnitTime t))| ≤ M * ((2 * Bφ + η) * η) := by
    have hψSqC : Continuous (Function.uncurry fun t x => (deriv (ψ t) x) ^ 2) := by
      simpa only [Function.uncurry, Pi.pow_def] using! hψCont1.pow 2
    have hφSqC : Continuous (Function.uncurry fun t x => (deriv (φ t) x) ^ 2) := by
      simpa only [Function.uncurry, Pi.pow_def] using! hφ.hCont1.pow 2
    have hC1 := continuous_integral_of_regularLimit hL hReg hψSqC
    have hC2 := continuous_integral_of_regularLimit hL hReg hφSqC
    rw [← intervalIntegral.integral_sub (hC1.intervalIntegrable 0 1) (hC2.intervalIntegrable 0 1)]
    calc |∫ t in (0 : ℝ)..1, _|
        ≤ ∫ t in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M * ((2 * Bφ + η) * η)) :=
          intervalIntegral.integral_mono_on zero_le_one ((hC1.sub hC2).abs.intervalIntegrable 0 1) intervalIntegrable_const
            fun t ht => hSliceBnd (by positivity) (clampUnitTime t)
              (hContBnd (hψSqC.comp (continuous_const.prodMk continuous_id)) ⟨(Bφ + η) ^ 2, fun x => by
                dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]
                rw [abs_pow]
                have h1 : |deriv (ψ t) x| ≤ Bφ + η := by
                  have := abs_sub_abs_le_abs_sub (deriv (ψ t) x) (deriv (φ t) x)
                  linarith [(hBφ t ht x).2.1, hClose1 t ht x]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2⟩ _)
              (hContBnd (hφSqC.comp (continuous_const.prodMk continuous_id)) ⟨Bφ ^ 2, fun x => by
                dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBφ t ht x).2.1 2⟩ _)
              (hCloseSq t ht)
      _ = M * ((2 * Bφ + η) * η) := by simp
  refine ⟨a, ha, ha1, ?_⟩
  -- Assemble the 5 differences in `matytsinDualJ ν ψ - matytsinDualJ ν φ`
  unfold matytsinDualJ
  have hDiffEq :
      ((∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
       (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) -
       (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
       (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t))) -
      ((∫ x, φ 1 x ∂ν unitTimeOne) - (∫ x, φ 0 x ∂ν unitTimeZero) -
       (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => φ s x) t ∂ν (clampUnitTime t)) -
       (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial φ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
       (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, (deriv (φ t) x) ^ 2 ∂ν (clampUnitTime t))) =
      ((∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, φ 1 x ∂ν unitTimeOne)) -
      ((∫ x, ψ 0 x ∂ν unitTimeZero) - (∫ x, φ 0 x ∂ν unitTimeZero)) -
      ((∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) -
       (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => φ s x) t ∂ν (clampUnitTime t))) -
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
       (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial φ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) -
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t)) -
       (∫ t in (0 : ℝ)..1, ∫ x, (deriv (φ t) x) ^ 2 ∂ν (clampUnitTime t))) := by ring
  rw [hDiffEq]
  have hTri : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ, |x₁ - x₂ - x₃ - (1 / 2) * x₄ - (1 / 2) * x₅| ≤
      |x₁| + |x₂| + |x₃| + (1 / 2) * |x₄| + (1 / 2) * |x₅| := fun x₁ x₂ x₃ x₄ x₅ => by
    have h1 := abs_sub (x₁ - x₂ - x₃ - (1 / 2) * x₄) ((1 / 2) * x₅)
    have h2 := abs_sub (x₁ - x₂ - x₃) ((1 / 2) * x₄)
    have h3 := abs_sub (x₁ - x₂) x₃
    have h4 := abs_sub x₁ x₂
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
    linarith only [h1, h2, h3, h4]
  have hSumLe : M * η + M * η + M * η + (1 / 2 : ℝ) * (M ^ 2 * η) + (1 / 2 : ℝ) * (M * ((2 * Bφ + η) * η)) ≤ ε := by
    have hCoef : 3 * M + M ^ 2 / 2 + M * Bφ + M / 2 ≤ 6 * (M + 1) * (M + Bφ + 1) := by nlinarith [hM0, hBφ0]
    have hQuad : M * η ^ 2 ≤ M * η := by
      calc M * η ^ 2 = M * (η * η) := by ring
        _ ≤ M * (1 * η) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηLe1 hηPos.le) hM0.le
        _ = M * η := by ring
    have hLin : (3 * M + M ^ 2 / 2 + M * Bφ + M / 2) * η ≤ ε := by
      have h1 : (3 * M + M ^ 2 / 2 + M * Bφ + M / 2) * η ≤
          6 * (M + 1) * (M + Bφ + 1) * (ε / (6 * (M + 1) * (M + Bφ + 1))) :=
        mul_le_mul hCoef hηBound hηPos.le (by positivity)
      have h2 : 6 * (M + 1) * (M + Bφ + 1) * (ε / (6 * (M + 1) * (M + Bφ + 1))) = ε := by
        field_simp [(by positivity : (M + 1) ≠ 0), (by positivity : M + Bφ + 1 ≠ 0)]
      linarith only [h1, h2]
    have hExpand : M * η + M * η + M * η + (1 / 2 : ℝ) * (M ^ 2 * η) + (1 / 2 : ℝ) * (M * ((2 * Bφ + η) * η)) =
        (3 * M + M ^ 2 / 2 + M * Bφ) * η + (1 / 2 : ℝ) * (M * η ^ 2) := by ring
    have hLin' : (3 * M + M ^ 2 / 2 + M * Bφ) * η + (1 / 2 : ℝ) * (M * η) =
        (3 * M + M ^ 2 / 2 + M * Bφ + M / 2) * η := by ring
    linarith only [hExpand, hLin', hQuad, hLin]
  exact (hTri _ _ _ _ _).trans (by linarith only [hE1, hE0, hET, hEDD, hESq, hSumLe])

/-- Real trigonometric polynomial of degree `K` obtained by truncating the complex Fourier
series of `f` on `[-R_per, R_per]` (period `T = 2 * R_per`) to frequencies `n ∈ [-K, K]`. -/
def fourierTrigPoly (R_per : ℝ) (hR : 0 < R_per) (f : ℝ → ℝ) (K : ℕ) : TrigPoly :=
  let T : ℝ := 2 * R_per
  have hab : -R_per < -R_per + T := lt_add_of_pos_right (-R_per) (by dsimp only [T]; positivity)
  (List.range (2 * K + 1)).map fun (j : ℕ) =>
    let n : ℤ := (j : ℤ) - (K : ℤ)
    let c : ℂ := AddCircle.fourierCoeffOn hab (fun x => (f x : ℂ)) n
    (2 * Real.pi * (n : ℝ) / T, c.re, -c.im)

/-- Evaluation identity: `(fourierTrigPoly R_per hR f K).eval x` is the real part of the
symmetric `K`-th partial Fourier sum of `f` on `AddCircle (2 * R_per)`. -/
theorem fourierTrigPoly_eval {R_per : ℝ} (hR : 0 < R_per) (f : ℝ → ℝ) (K : ℕ) (x : ℝ) :
    let T : ℝ := 2 * R_per
    let hab : -R_per < -R_per + T := lt_add_of_pos_right (-R_per) (by dsimp only [T]; positivity)
    letI : Fact (0 < T) := ⟨by dsimp only [T]; positivity⟩
    (fourierTrigPoly R_per hR f K).eval x =
      (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        AddCircle.fourierCoeffOn hab (fun y => (f y : ℂ)) n * AddCircle.fourier (T := T) n (x : AddCircle T)).re := by
  intro T hab
  haveI : Fact (0 < T) := ⟨by dsimp only [T]; positivity⟩
  unfold fourierTrigPoly TrigPoly.eval
  rw [List.map_map, list_sum_map_range, Complex.re_sum]
  refine Finset.sum_nbij (fun j : ℕ => (j : ℤ) - (K : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    dsimp only at h; omega
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_Icc] at hn
    refine ⟨(n + (K : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]; omega
    · dsimp only; omega
  · intro j _
    dsimp only [Function.comp_apply]
    let n : ℤ := (j : ℤ) - (K : ℤ)
    let c : ℂ := AddCircle.fourierCoeffOn hab (fun y => (f y : ℂ)) n
    have hExp : AddCircle.fourier (T := T) n (x : AddCircle T) =
        Complex.exp ((2 * Real.pi * (n : ℝ) / T * x : ℝ) * Complex.I) := by
      rw [AddCircle.fourier_coe_apply]
      congr 1
      push_cast; ring
    change c.re * Real.cos (2 * Real.pi * (n : ℝ) / T * x) +
      (-c.im) * Real.sin (2 * Real.pi * (n : ℝ) / T * x) =
      (c * AddCircle.fourier (T := T) n (x : AddCircle T)).re
    rw [hExp, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
    ring

/-- Integration by parts for Fourier coefficients of a `C¹` function vanishing at `±R_per`,
valid for EVERY integer `n : ℤ` (including `n = 0`!). -/
theorem fourierCoeffOn_deriv_of_vanish {R_per : ℝ} (hR : 0 < R_per) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hLo : f (-R_per) = 0) (hHi : f R_per = 0) (n : ℤ) :
    let T : ℝ := 2 * R_per
    let hab : -R_per < -R_per + T := lt_add_of_pos_right (-R_per) (by dsimp only [T]; positivity)
    AddCircle.fourierCoeffOn hab (fun x => ((deriv f x : ℝ) : ℂ)) n =
      (2 * Real.pi * Complex.I * (n : ℂ) / (T : ℂ)) * AddCircle.fourierCoeffOn hab (fun x => (f x : ℂ)) n := by
  intro T hab
  have hTpos : 0 < T := by dsimp only [T]; positivity
  have hEnd : -R_per + T = R_per := by dsimp only [T]; ring
  have hDerivC (x : ℝ) : HasDerivAt (fun y : ℝ => (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
    (hf.differentiable one_ne_zero x).hasDerivAt.ofReal_comp
  have hIntC : IntervalIntegrable (fun x : ℝ => ((deriv f x : ℝ) : ℂ)) volume (-R_per) (-R_per + T) :=
    (Complex.continuous_ofReal.comp (hf.continuous_deriv le_rfl)).intervalIntegrable _ _
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_div, zero_mul]
    rw [AddCircle.fourierCoeffOn_eq_integral]
    have hF0 : ∀ x : ℝ, AddCircle.fourier (T := (-R_per + T) - (-R_per)) (0 : ℤ) (x : AddCircle ((-R_per + T) - (-R_per))) = 1 :=
      fun x => by simp
    simp_rw [neg_zero, hF0, one_smul]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R_per) (b := -R_per + T)
      (fun x _ => hDerivC x) hIntC
    rw [hFTC, hEnd, hHi, hLo, sub_self, smul_zero]
  · have hIBP := AddCircle.fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hDerivC x) hIntC
    have hfEnd : f (-R_per + T) = 0 := by rw [hEnd]; exact hHi
    have hSubT : ((-R_per + T : ℝ) : ℂ) - ((-R_per : ℝ) : ℂ) = (T : ℂ) := by push_cast; ring
    rw [hfEnd, hLo, sub_self, mul_zero, zero_sub, hSubT] at hIBP
    have hDen1 : (-2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hn)
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [hIBP]
    field_simp [hDen1, hTne, hnC]

/-- Exact list-level derivative preservation for `fourierTrigPoly`! -/
theorem fourierTrigPoly_deriv1 {R_per : ℝ} (hR : 0 < R_per) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hLo : f (-R_per) = 0) (hHi : f R_per = 0) (K : ℕ) :
    (fourierTrigPoly R_per hR f K).deriv1 = fourierTrigPoly R_per hR (deriv f) K := by
  unfold fourierTrigPoly TrigPoly.deriv1
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  dsimp only [Function.comp_apply]
  have hD := fourierCoeffOn_deriv_of_vanish hR hf hLo hHi ((j : ℤ) - (K : ℤ))
  dsimp only at hD
  let ω : ℝ := 2 * Real.pi * (((j : ℤ) - (K : ℤ) : ℤ) : ℝ) / (2 * R_per)
  have hEqC : (2 * (Real.pi : ℂ) * Complex.I * (((j : ℤ) - (K : ℤ) : ℤ) : ℂ) / ((2 * R_per : ℝ) : ℂ)) =
      (ω : ℂ) * Complex.I := by
    dsimp only [ω]; push_cast; ring
  rw [hEqC] at hD
  ext1
  · rfl
  · rw [hD]
    ext1 <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero] <;>
      dsimp only [ω] <;> ring

/-- Uniform `O(1 / K)` Fourier approximation on `[-R_per, R_per]` for any `C²` function
vanishing near `±R_per` with `|g''| ≤ B₂`. -/
theorem fourierTrigPoly_eval_sub_abs_le {R_per B₂ : ℝ} (hR : 1 < R_per) (hB₂ : 0 ≤ B₂)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgSupp : ∀ x, R_per - 1 < |x| → g x = 0)
    (hgBnd : ∀ x, |deriv (deriv g) x| ≤ B₂) {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : x ∈ Icc (-R_per) R_per) :
    |(fourierTrigPoly R_per (by linarith) g K).eval x - g x| ≤
      (2 * (R_per / Real.pi) ^ 2 * B₂) / (K : ℝ) := by
  have hR0 : 0 < R_per := by linarith
  let T : ℝ := 2 * R_per
  have hT0 : 0 < T := by dsimp only [T]; positivity
  haveI : Fact (0 < T) := ⟨hT0⟩
  have hab : -R_per < -R_per + T := lt_add_of_pos_right (-R_per) hT0
  have hEnd : -R_per + T = R_per := by dsimp only [T]; ring
  have hLo : g (-R_per) = 0 := hgSupp (-R_per) (by rw [abs_neg, abs_of_pos hR0]; linarith)
  have hHi : g R_per = 0 := hgSupp R_per (by rw [abs_of_pos hR0]; linarith)
  have hDLo : deriv g (-R_per) = 0 := deriv_eq_zero_of_supp hgSupp (by rw [abs_neg, abs_of_pos hR0]; linarith)
  have hDHi : deriv g R_per = 0 := deriv_eq_zero_of_supp hgSupp (by rw [abs_of_pos hR0]; linarith)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg1 : ContDiff ℝ 1 (deriv g) :=
    contDiffOn_univ.mp (hg.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  -- Decay bound `‖c_n(g)‖ ≤ C / n²` for `n ≠ 0` where `C = (R_per / π)² * B₂`!
  let c (n : ℤ) : ℂ := AddCircle.fourierCoeffOn hab (fun y => (g y : ℂ)) n
  let C : ℝ := (R_per / Real.pi) ^ 2 * B₂
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hcBound (n : ℤ) (hn : n ≠ 0) : ‖c n‖ ≤ C / ((n : ℝ) ^ 2) := by
    have h1 := fourierCoeffOn_deriv_of_vanish hR0 hg1 hLo hHi n
    have h2 := fourierCoeffOn_deriv_of_vanish hR0 hdg1 hDLo hDHi n
    dsimp only at h1 h2
    rw [h1] at h2
    -- Bound `‖AddCircle.fourierCoeffOn hab (g'') n‖ ≤ B₂`
    have hNorm2 : ‖AddCircle.fourierCoeffOn hab (fun y => ((deriv (deriv g) y : ℝ) : ℂ)) n‖ ≤ B₂ := by
      have hSubT : (-R_per + T) - -R_per = T := by ring
      rw [AddCircle.fourierCoeffOn_eq_integral, norm_smul, Real.norm_eq_abs, hSubT, abs_of_pos (by positivity)]
      have hIntB : ‖∫ y in (-R_per)..(-R_per + T), AddCircle.fourier (-n) (y : AddCircle ((-R_per + T) - -R_per)) • ((deriv (deriv g) y : ℝ) : ℂ)‖ ≤
          B₂ * |(-R_per + T) - -R_per| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
        rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hF1 : ‖AddCircle.fourier (T := (-R_per + T) - -R_per) (-n) (y : AddCircle ((-R_per + T) - -R_per))‖ = 1 := by
          rw [AddCircle.fourier_coe_apply]
          have hArg : 2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (y : ℂ) / (((-R_per + T) - -R_per : ℝ) : ℂ) =
              ((2 * Real.pi * ((-n : ℤ) : ℝ) * y / ((-R_per + T) - -R_per) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hArg, Complex.norm_exp_ofReal_mul_I]
        rw [hF1, one_mul]; exact hgBnd y
      rw [hSubT, abs_of_pos hT0] at hIntB
      calc (1 / T) * ‖∫ y in (-R_per)..(-R_per + T), _‖
          ≤ (1 / T) * (B₂ * T) := mul_le_mul_of_nonneg_left hIntB (by positivity)
        _ = B₂ := by field_simp [hT0.ne']
    have hNormFac : ‖2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ)‖ = Real.pi * |(n : ℝ)| / R_per := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hT0]
      dsimp only [T]; field_simp [hR0.ne']
    have hEqNorm : ‖AddCircle.fourierCoeffOn hab (fun y => ((deriv (deriv g) y : ℝ) : ℂ)) n‖ =
        (Real.pi * |(n : ℝ)| / R_per) ^ 2 * ‖c n‖ := by
      rw [h2, norm_mul, norm_mul, hNormFac]; dsimp only [c]; ring
    have hFacPos : 0 < (Real.pi * |(n : ℝ)| / R_per) ^ 2 := by
      have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have : 0 < |(n : ℝ)| := abs_pos.mpr hnR
      positivity
    rw [hEqNorm] at hNorm2
    have hDiv := (le_div_iff₀' hFacPos).mpr hNorm2
    refine hDiv.trans_eq ?_
    dsimp only [C]
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [div_pow, mul_pow, sq_abs]
    field_simp [hR0.ne', Real.pi_pos.ne', hnR]
  -- Lift `g` continuously to `AddCircle T` and apply `AddCircle.hasSum_fourier_series_apply_of_summable`!
  let gLift : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIco T (-R_per) (fun y => (g y : ℂ)),
      AddCircle.liftIco_continuous (by rw [hEnd, hLo, hHi])
        (Complex.continuous_ofReal.comp hg.continuous).continuousOn⟩
  have hCoeffEq (n : ℤ) : AddCircle.fourierCoeff gLift n = c n := by
    change AddCircle.fourierCoeff (AddCircle.liftIco T (-R_per) (fun y => (g y : ℂ))) n = _
    exact fourierCoeff_liftIco_eq (fun y => (g y : ℂ)) n
  have hSummable : Summable (AddCircle.fourierCoeff gLift) := by
    have hSumNorm : Summable (fun n : ℤ => ‖c n‖) := by
      have hSq : Summable (fun n : ℤ => if n = 0 then ‖c 0‖ else C / ((n : ℝ) ^ 2)) := by
        have hInv2 : Summable (fun n : ℤ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
          have h1 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) := by
            simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
          rw [summable_int_iff_summable_nat_and_neg]
          refine ⟨by simpa using h1, ?_⟩
          convert h1 using 1; ext m; push_cast; ring
        have hCMul : Summable (fun n : ℤ => C / ((n : ℝ) ^ 2)) := by
          simpa only [mul_one_div] using hInv2.mul_left C
        refine hCMul.congr_cofinite ?_
        rw [Filter.EventuallyEq, Filter.eventually_cofinite]
        refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
        by_contra h0
        exact hn (by rw [if_neg (by simpa using h0)])
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · rw [if_neg hn]; exact hcBound n hn) hSq
    refine Summable.of_norm ?_
    simpa only [hCoeffEq] using hSumNorm
  have hHasSum := AddCircle.hasSum_fourier_series_apply_of_summable hSummable (x : AddCircle T)
  have hLiftVal : gLift (x : AddCircle T) = (g x : ℂ) := by
    change AddCircle.liftIco T (-R_per) (fun y => (g y : ℂ)) (x : AddCircle T) = (g x : ℂ)
    by_cases hxLt : x < R_per
    · exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith⟩
    · have hxEq : x = R_per := le_antisymm hx.2 (le_of_not_gt hxLt)
      rw [hxEq]
      have hPer : (R_per : AddCircle T) = ((-R_per : ℝ) : AddCircle T) := by
        conv_lhs => rw [← hEnd]
        exact AddCircle.coe_add_period T (-R_per)
      rw [hPer, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, hLo, hHi]
  rw [hLiftVal] at hHasSum
  simp_rw [hCoeffEq, smul_eq_mul] at hHasSum
  -- Symmetric partial sums `S(N) → (g x : ℂ)` with explicit telescoping tail `≤ 2 C / K`!
  let S (N : ℕ) : ℂ := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * AddCircle.fourier (T := T) n (x : AddCircle T)
  have hSTend : Tendsto S atTop (𝓝 (g x : ℂ)) := by
    have hCof : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n ∈ s, Int.natAbs n ≤ M := by
        by_cases hs : s.Nonempty
        · exact ⟨s.sup' hs Int.natAbs, fun n hn => Finset.le_sup' Int.natAbs hn⟩
        · exact ⟨0, fun n hn => absurd ⟨n, hn⟩ hs⟩
      refine ⟨M, fun N hN n hn => ?_⟩
      have hAbs : Int.natAbs n ≤ N := (hM n hn).trans hN
      rw [Finset.mem_Icc]; omega
    exact hHasSum.comp hCof
  have hTailLe (N : ℕ) (hKN : K ≤ N) : ‖S N - S K‖ ≤ 2 * C / (K : ℝ) := by
    -- Induction on `d = N - K`: `‖S (K + d) - S K‖ ≤ 2 * C * (1 / K - 1 / (K + d))`
    have hInd : ∀ d : ℕ, ‖S (K + d) - S K‖ ≤ 2 * C * (1 / (K : ℝ) - 1 / ((K + d : ℕ) : ℝ)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hStep : S (K + (d + 1)) - S (K + d) =
            c ((K + d + 1 : ℕ) : ℤ) * AddCircle.fourier (T := T) ((K + d + 1 : ℕ) : ℤ) (x : AddCircle T) +
            c (-((K + d + 1 : ℕ) : ℤ)) * AddCircle.fourier (T := T) (-((K + d + 1 : ℕ) : ℤ)) (x : AddCircle T) := by
          dsimp only [S]
          have hSub : Finset.Icc (-((K + d : ℕ) : ℤ)) ((K + d : ℕ) : ℤ) ⊆
              Finset.Icc (-((K + (d + 1) : ℕ) : ℤ)) ((K + (d + 1) : ℕ) : ℤ) :=
            Finset.Icc_subset_Icc (by omega) (by omega)
          have hSdiff : Finset.Icc (-((K + (d + 1) : ℕ) : ℤ)) ((K + (d + 1) : ℕ) : ℤ) \
              Finset.Icc (-((K + d : ℕ) : ℤ)) ((K + d : ℕ) : ℤ) =
              {((K + d + 1 : ℕ) : ℤ), -((K + d + 1 : ℕ) : ℤ)} := by
            ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
            omega
          have hNe : (((K + d + 1 : ℕ) : ℤ)) ≠ -(((K + d + 1 : ℕ) : ℤ)) := by omega
          rw [← Finset.sum_sdiff hSub, hSdiff, Finset.sum_pair hNe]; ring
        have hF1 (n : ℤ) : ‖AddCircle.fourier (T := T) n (x : AddCircle T)‖ = 1 := by
          rw [AddCircle.fourier_coe_apply]
          have hArg : 2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (T : ℂ) =
              ((2 * Real.pi * (n : ℝ) * x / T : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hArg, Complex.norm_exp_ofReal_mul_I]
        have hmPos : (0 : ℝ) < (K + d : ℕ) := by exact_mod_cast (show 0 < K + d by omega)
        have hm1Pos : (0 : ℝ) < (K + d + 1 : ℕ) := by exact_mod_cast (show 0 < K + d + 1 by omega)
        have hStepNorm : ‖S (K + (d + 1)) - S (K + d)‖ ≤
            2 * C * (1 / ((K + d : ℕ) : ℝ) - 1 / ((K + d + 1 : ℕ) : ℝ)) := by
          rw [hStep]
          have h1 : ‖c ((K + d + 1 : ℕ) : ℤ) * AddCircle.fourier (T := T) ((K + d + 1 : ℕ) : ℤ) (x : AddCircle T)‖ ≤
              C / (((K + d + 1 : ℕ) : ℝ) ^ 2) := by
            rw [norm_mul, hF1, mul_one]
            simpa using hcBound ((K + d + 1 : ℕ) : ℤ) (by omega)
          have h2 : ‖c (-((K + d + 1 : ℕ) : ℤ)) * AddCircle.fourier (T := T) (-((K + d + 1 : ℕ) : ℤ)) (x : AddCircle T)‖ ≤
              C / (((K + d + 1 : ℕ) : ℝ) ^ 2) := by
            rw [norm_mul, hF1, mul_one]
            refine (hcBound (-((K + d + 1 : ℕ) : ℤ)) (by omega)).trans_eq ?_
            congr 1; push_cast; ring
          have hTele : (1 : ℝ) / (((K + d + 1 : ℕ) : ℝ) ^ 2) ≤
              1 / ((K + d : ℕ) : ℝ) - 1 / ((K + d + 1 : ℕ) : ℝ) := by
            have hEq : (1 : ℝ) / ((K + d : ℕ) : ℝ) - 1 / ((K + d + 1 : ℕ) : ℝ) =
                1 / (((K + d : ℕ) : ℝ) * ((K + d + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [hmPos.ne', hm1Pos.ne']; ring
            rw [hEq]
            refine one_div_le_one_div_of_le (mul_pos hmPos hm1Pos) ?_
            rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hm1Pos.le
          calc ‖c _ * _ + c _ * _‖ ≤ ‖c _ * _‖ + ‖c _ * _‖ := norm_add_le _ _
            _ ≤ C / (((K + d + 1 : ℕ) : ℝ) ^ 2) + C / (((K + d + 1 : ℕ) : ℝ) ^ 2) := add_le_add h1 h2
            _ = 2 * C * (1 / (((K + d + 1 : ℕ) : ℝ) ^ 2)) := by ring
            _ ≤ 2 * C * (1 / ((K + d : ℕ) : ℝ) - 1 / ((K + d + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hTele (by linarith)
        have hTri : ‖S (K + (d + 1)) - S K‖ ≤ ‖S (K + (d + 1)) - S (K + d)‖ + ‖S (K + d) - S K‖ := by
          rw [show S (K + (d + 1)) - S K = (S (K + (d + 1)) - S (K + d)) + (S (K + d) - S K) by ring]
          exact norm_add_le _ _
        have hCast : ((K + (d + 1) : ℕ) : ℝ) = ((K + d + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hCast]; linarith only [hTri, hStepNorm, ih]
    have hD := hInd (N - K)
    rw [Nat.add_sub_of_le hKN] at hD
    have hPos : 0 ≤ 1 / (N : ℝ) := by positivity
    calc ‖S N - S K‖ ≤ 2 * C * (1 / (K : ℝ) - 1 / (N : ℝ)) := hD
      _ ≤ 2 * C * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * C / (K : ℝ) := by ring
  have hNormLim : Tendsto (fun N : ℕ => ‖S N - S K‖) atTop (𝓝 ‖(g x : ℂ) - S K‖) :=
    (hSTend.sub tendsto_const_nhds).norm
  have hFinalNorm : ‖(g x : ℂ) - S K‖ ≤ 2 * C / (K : ℝ) :=
    le_of_tendsto hNormLim (eventually_ge_atTop K |>.mono fun N hN => hTailLe N hN)
  have hEvalEq : (fourierTrigPoly R_per hR0 g K).eval x = (S K).re := fourierTrigPoly_eval hR0 g K x
  rw [hEvalEq, abs_sub_comm]
  have hReEq : g x - (S K).re = ((g x : ℂ) - S K).re := by simp
  rw [hReEq]
  dsimp only [C] at hFinalNorm
  refine ((Complex.abs_re_le_norm _).trans hFinalNorm).trans_eq ?_
  ring

private theorem intervalIntegral_weighted_time_sub {a b t₁ t₂ : ℝ}
    (hab : a ≤ b) (ht : t₁ ≤ t₂) {W F₁ F₂ : ℝ → ℂ} {D : ℝ → ℝ → ℂ}
    (hW : Continuous W) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hD : Continuous (Function.uncurry D))
    (hFTC : ∀ y, F₂ y - F₁ y = ∫ t in t₁..t₂, D t y) :
    (∫ y in a..b, W y • F₂ y) - (∫ y in a..b, W y • F₁ y) =
      ∫ t in t₁..t₂, ∫ y in a..b, W y • D t y := by
  let K (y t : ℝ) : ℂ := W y • D t y
  have hK : Continuous (Function.uncurry K) :=
    (hW.comp continuous_fst).smul (hD.comp (continuous_snd.prodMk continuous_fst))
  have hKI : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc t₁ t₂))) := by
    rw [Measure.prod_restrict]
    exact (hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h₂ : IntervalIntegrable (fun y => W y • F₂ y) volume a b :=
    (hW.smul hF₂).intervalIntegrable a b
  have h₁ : IntervalIntegrable (fun y => W y • F₁ y) volume a b :=
    (hW.smul hF₁).intervalIntegrable a b
  erw [← intervalIntegral.integral_sub h₂ h₁, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le ht]
  have hPoint (y : ℝ) : W y • F₂ y - W y • F₁ y = ∫ t in Ioc t₁ t₂, K y t := by
    rw [← smul_sub, hFTC y, intervalIntegral.integral_of_le ht, ← integral_smul]
  change (∫ y in Ioc a b, W y • F₂ y - W y • F₁ y) = _
  simp_rw [hPoint]
  rw [integral_integral_swap (f := K) hKI]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [intervalIntegral.integral_of_le hab]

set_option maxHeartbeats 4000000 in
private theorem fourierCoeffOn_spatialMoll_time_sub {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ)
    {a R_per : ℝ} (ha : 0 < a) (hR : 0 < R_per)
    (hab : -R_per < -R_per + 2 * R_per) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (n : ℤ) :
    let ψ := spatialMollTest φ a ha
    AddCircle.fourierCoeffOn hab (fun y => (ψ t₂ y : ℂ)) n - AddCircle.fourierCoeffOn hab (fun y => (ψ t₁ y : ℂ)) n =
      ∫ s in t₁..t₂, AddCircle.fourierCoeffOn hab (fun y => ((deriv (fun r => ψ r y) s : ℝ) : ℂ)) n := by
  intro ψ
  obtain ⟨_, hψCD, _, _, hψDt, _, _, _⟩ := spatialMollTest_props hφ ha
  have hψContT : Continuous (Function.uncurry fun s y => deriv (fun r => ψ r y) s) := by
    have hChange (F : ℝ → ℝ) (y : ℝ) : (∫ z : ℝ, symmMoll1D a ha (y - z) * F z) = ∫ u : ℝ, symmMoll1D a ha u * F (y - u) := by
      have h1 := integral_sub_left_eq_self (fun u : ℝ => symmMoll1D a ha (y - u) * F u) volume y
      convert h1.symm using 1; congr 1; funext u; rw [sub_sub_cancel]
    have hEq : Function.uncurry (fun s y => deriv (fun r => ψ r y) s) =
        fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * deriv (fun r => φ r (p.2 - u)) p.1 :=
      funext fun ⟨s, y⟩ => by change deriv (fun r => ψ r y) s = _; rw [(hψDt s y).deriv, hChange]
    rw [hEq]
    exact continuous_spatialMoll_conv (F := fun t x => deriv (fun s => φ s x) t)
      ha hφ.hContT hφ.deriv_supp.2.2.1
  let A := -R_per
  let B := -R_per + 2 * R_per
  let W (y : ℝ) : ℂ := AddCircle.fourier (T := B - A) (-n) (y : AddCircle (B - A))
  have hW : Continuous W :=
    (map_continuous (AddCircle.fourier (-n))).comp (AddCircle.continuous_mk' (B - A))
  let D (t y : ℝ) : ℂ := (deriv (fun r => ψ r y) t : ℝ)
  have hD : Continuous (Function.uncurry D) := Complex.continuous_ofReal.comp hψContT
  have hFTC (y : ℝ) : ((ψ t₂ y : ℂ) - (ψ t₁ y : ℂ)) = ∫ t in t₁..t₂, D t y := by
    change ((ψ t₂ y : ℂ) - (ψ t₁ y : ℂ)) =
      ∫ t in t₁..t₂, ((deriv (fun r => ψ r y) t : ℝ) : ℂ)
    rw [← Complex.ofReal_sub, intervalIntegral.integral_ofReal]
    congr 1
    have hSlice : Continuous (fun t => deriv (fun r => ψ r y) t) :=
      Continuous.comp (g := Function.uncurry (fun t x => deriv (fun r => ψ r x) t))
        (f := fun t : ℝ => (t, y)) hψContT (continuous_id.prodMk continuous_const)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₁) (b := t₂)
      (f := fun t => ψ t y) (fun t _ => ((hψDt t y).differentiableAt).hasDerivAt)
      (hSlice.intervalIntegrable t₁ t₂)).symm
  have hDiff := intervalIntegral_weighted_time_sub hab.le ht hW
    (Complex.continuous_ofReal.comp (hψCD t₁).continuous)
    (Complex.continuous_ofReal.comp (hψCD t₂).continuous) hD hFTC
  simp_rw [AddCircle.fourierCoeffOn_eq_integral]
  rw [← smul_sub, intervalIntegral.integral_smul]
  exact congrArg (fun z : ℂ => (1 / (B - A)) • z) hDiff

set_option maxHeartbeats 1300000 in
private theorem fourierTrigPoly_eval_exp {R_per : ℝ} (hR : 0 < R_per)
    (hab : -R_per < -R_per + 2 * R_per) (f : ℝ → ℝ) (K : ℕ) (x : ℝ) :
    (fourierTrigPoly R_per hR f K).eval x =
      (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        AddCircle.fourierCoeffOn hab (fun y => (f y : ℂ)) n *
        Complex.exp ((2 * Real.pi * (n : ℝ) / (2 * R_per) * x : ℝ) * Complex.I)).re := by
  haveI : Fact (0 < 2 * R_per) := ⟨by positivity⟩
  rw [fourierTrigPoly_eval hR f K x]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [AddCircle.fourier_coe_apply]
  congr 1; push_cast; ring

private theorem re_sub_sum_eq_integral_re_sum (S : Finset ℤ) (a b e : ℤ → ℂ)
    (c : ℤ → ℝ → ℂ) (t₁ t₂ : ℝ)
    (hSub : ∀ n ∈ S, a n - b n = ∫ s in t₁..t₂, c n s)
    (hInt : ∀ n ∈ S, IntervalIntegrable (fun s => c n s * e n) volume t₁ t₂) :
    (∑ n ∈ S, a n * e n).re - (∑ n ∈ S, b n * e n).re =
      ∫ s in t₁..t₂, (∑ n ∈ S, c n s * e n).re := by
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  have hSum : (∑ n ∈ S, (a n * e n - b n * e n)) =
      ∫ s in t₁..t₂, ∑ n ∈ S, c n s * e n := by
    rw [intervalIntegral.integral_finsetSum hInt]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← sub_mul, hSub n hn, intervalIntegral.integral_mul_const]
  rw [hSum]
  have hFunEq : (fun s => ∑ n ∈ S, c n s * e n) = ∑ n ∈ S, fun s => c n s * e n := by
    funext s; simp only [Finset.sum_apply]
  have hIntSum : IntervalIntegrable (fun s => ∑ n ∈ S, c n s * e n) volume t₁ t₂ := by
    rw [hFunEq]; exact IntervalIntegrable.sum S hInt
  exact (Complex.reCLM.intervalIntegral_comp_comm hIntSum).symm

set_option maxHeartbeats 2000000 in
/-- Exact time-increment identity for `fourierTrigPoly` of `spatialMollTest φ a ha`:
`Φ_K(t₂).eval x - Φ_K(t₁).eval x = ∫_{t₁}^{t₂} (Φ_K of ∂_t φ_a(s)).eval x ds`. -/
theorem fourierTrigPoly_spatialMoll_time_sub {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ)
    {a R_per : ℝ} (ha : 0 < a) (hR : 0 < R_per) (K : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x : ℝ) :
    let ψ := spatialMollTest φ a ha
    (fourierTrigPoly R_per hR (ψ t₂) K).eval x - (fourierTrigPoly R_per hR (ψ t₁) K).eval x =
      ∫ s in t₁..t₂, (fourierTrigPoly R_per hR (fun y => deriv (fun r => ψ r y) s) K).eval x := by
  intro ψ
  have hab : -R_per < -R_per + 2 * R_per := lt_add_of_pos_right (-R_per) (by positivity)
  obtain ⟨_, _, _, _, hψDt, _, _, _⟩ := spatialMollTest_props hφ ha
  have hψContT : Continuous (Function.uncurry fun s y => deriv (fun r => ψ r y) s) := by
    have hChange (F : ℝ → ℝ) (y : ℝ) : (∫ z : ℝ, symmMoll1D a ha (y - z) * F z) = ∫ u : ℝ, symmMoll1D a ha u * F (y - u) := by
      have h1 := integral_sub_left_eq_self (fun u : ℝ => symmMoll1D a ha (y - u) * F u) volume y
      convert h1.symm using 1; congr 1; funext u; rw [sub_sub_cancel]
    have hEq : Function.uncurry (fun s y => deriv (fun r => ψ r y) s) =
        fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * deriv (fun r => φ r (p.2 - u)) p.1 :=
      funext fun ⟨s, y⟩ => by change deriv (fun r => ψ r y) s = _; rw [(hψDt s y).deriv, hChange]
    rw [hEq]
    exact continuous_spatialMoll_conv (F := fun t x => deriv (fun s => φ s x) t)
      ha hφ.hContT hφ.deriv_supp.2.2.1
  have hModeInt (n : ℤ) : IntervalIntegrable (fun s : ℝ =>
      AddCircle.fourierCoeffOn hab (fun y => ((deriv (fun r => ψ r y) s : ℝ) : ℂ)) n *
      Complex.exp ((2 * Real.pi * (n : ℝ) / (2 * R_per) * x : ℝ) * Complex.I)) volume t₁ t₂ := by
    refine (Continuous.mul ?_ continuous_const).intervalIntegrable t₁ t₂
    simp_rw [AddCircle.fourierCoeffOn_eq_integral]
    refine continuous_const.smul ?_
    have hF : Continuous (fun p : ℝ × ℝ => AddCircle.fourier (T := (-R_per + 2 * R_per) - -R_per) (-n)
        (p.2 : AddCircle ((-R_per + 2 * R_per) - -R_per)) • ((deriv (fun r => ψ r p.2) p.1 : ℝ) : ℂ)) :=
      ((map_continuous (AddCircle.fourier (-n))).comp ((AddCircle.continuous_mk' _).comp continuous_snd)).smul
        (Complex.continuous_ofReal.comp hψContT)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF (-R_per) (-R_per + 2 * R_per)
  rw [fourierTrigPoly_eval_exp hR hab (ψ t₂) K x, fourierTrigPoly_eval_exp hR hab (ψ t₁) K x,
    intervalIntegral.integral_congr (fun s _ => fourierTrigPoly_eval_exp hR hab (fun y => deriv (fun r => ψ r y) s) K x)]
  exact re_sub_sum_eq_integral_re_sum (Finset.Icc (-(K : ℤ)) (K : ℤ))
    (fun n => AddCircle.fourierCoeffOn hab (fun y => (ψ t₂ y : ℂ)) n)
    (fun n => AddCircle.fourierCoeffOn hab (fun y => (ψ t₁ y : ℂ)) n)
    (fun n => Complex.exp ((2 * Real.pi * (n : ℝ) / (2 * R_per) * x : ℝ) * Complex.I))
    (fun n s => AddCircle.fourierCoeffOn hab (fun y => ((deriv (fun r => ψ r y) s : ℝ) : ℂ)) n)
    t₁ t₂
    (fun n _ => fourierCoeffOn_spatialMoll_time_sub hφ ha hR hab ht n)
    (fun n _ => hModeInt n)

/-! ### Part 3: Discretized Action Lower Bound and Disintegration LDP Comparison -/

/-- Uniform bound on `norm0` of `fourierTrigPoly R_per hR g K` for bounded continuous `g`. -/
private theorem fourierTrigPoly_norm0_le {R_per B : ℝ} (hR : 0 < R_per) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : Continuous g) (hgB : ∀ x, |g x| ≤ B) (K : ℕ) :
    (fourierTrigPoly R_per hR g K).norm0 ≤ 2 * (2 * (K : ℝ) + 1) * B := by
  let T : ℝ := 2 * R_per
  have hT0 : 0 < T := by dsimp only [T]; positivity
  have hab : -R_per < -R_per + T := lt_add_of_pos_right (-R_per) hT0
  have hCoeffB (n : ℤ) : ‖AddCircle.fourierCoeffOn hab (fun x => (g x : ℂ)) n‖ ≤ B := by
    have hSubT : (-R_per + T) - -R_per = T := by ring
    rw [AddCircle.fourierCoeffOn_eq_integral, norm_smul, Real.norm_eq_abs, hSubT, abs_of_pos (by positivity)]
    have hIntB : ‖∫ y in (-R_per)..(-R_per + T), AddCircle.fourier (-n) (y : AddCircle ((-R_per + T) - -R_per)) • (g y : ℂ)‖ ≤
        B * |(-R_per + T) - -R_per| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
      rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hF1 : ‖AddCircle.fourier (T := (-R_per + T) - -R_per) (-n) (y : AddCircle ((-R_per + T) - -R_per))‖ = 1 := by
        rw [AddCircle.fourier_coe_apply]
        have hArg : 2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (y : ℂ) / (((-R_per + T) - -R_per : ℝ) : ℂ) =
            ((2 * Real.pi * ((-n : ℤ) : ℝ) * y / ((-R_per + T) - -R_per) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hArg, Complex.norm_exp_ofReal_mul_I]
      rw [hF1, one_mul]; exact hgB y
    rw [hSubT, abs_of_pos hT0] at hIntB
    calc (1 / T) * ‖∫ y in (-R_per)..(-R_per + T), _‖ ≤ (1 / T) * (B * T) := mul_le_mul_of_nonneg_left hIntB (by positivity)
      _ = B := by field_simp [hT0.ne']
  unfold fourierTrigPoly TrigPoly.norm0
  rw [List.map_map, list_sum_map_range]
  calc ∑ j ∈ Finset.range (2 * K + 1), _
      ≤ ∑ _ ∈ Finset.range (2 * K + 1), (2 * B) := by
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [Function.comp_apply]
        rw [abs_neg]
        have h1 := (Complex.abs_re_le_norm _).trans (hCoeffB ((j : ℤ) - (K : ℤ)))
        have h2 := (Complex.abs_im_le_norm _).trans (hCoeffB ((j : ℤ) - (K : ℤ)))
        linarith only [h1, h2]
    _ = ((2 * K + 1 : ℕ) : ℝ) * (2 * B) := by simp
    _ = 2 * (2 * (K : ℝ) + 1) * B := by push_cast; ring

/-- Exact telescoping identity rewriting `discreteMatytsinJ` in terms of empirical measures
`μ_m = tallEmpiricalMeasure k (x_m / √k)` and `Φ_full : ℕ → TrigPoly`. -/
private theorem discreteMatytsinJ_eq_empirical_sum {n k N : ℕ} (hk : 0 < k) (hN : 1 ≤ N)
    (Φ_full : ℕ → TrigPoly) (x₀ : Fin n → ℝ) (z : Fin N → Fin n → ℝ) :
    let Δ : ℝ := 1 / (N : ℝ)
    let Φ : Fin N → TrigPoly := fun m => Φ_full m.val
    let xAt (r : ℕ) : Fin n → ℝ := if h0 : r = 0 then x₀ else if hN' : r - 1 < N then z ⟨r - 1, hN'⟩ else x₀
    let μ (r : ℕ) : Measure ℝ := tallEmpiricalMeasure k (fun i => xAt r i / Real.sqrt (k : ℝ))
    discreteMatytsinJ (k := k) Δ Φ x₀ z =
      (∫ x, (Φ_full N).eval x ∂μ N) - (∫ x, (Φ_full 0).eval x ∂μ 0) -
      (∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂μ (m.val + 1)) -
      (1 / 2 : ℝ) * Δ * (∑ m : Fin N, ∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂μ m.val ∂μ m.val) -
      (1 / 2 : ℝ) * Δ * (∑ m : Fin N, ∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂μ m.val) := by
  intro Δ Φ xAt μ
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  -- First rewrite each term of `discreteMatytsinJ` as an empirical integral!
  have hPrevEq (m : Fin N) : (if h : m.val = 0 then x₀ else z ⟨m.val - 1, by omega⟩) = xAt m.val := by
    dsimp only [xAt]
    by_cases hm : m.val = 0
    · rw [dif_pos hm, dif_pos hm]
    · rw [dif_neg hm, dif_neg hm, dif_pos (by omega)]
  have hNextEq (m : Fin N) : z m = xAt (m.val + 1) := by
    dsimp only [xAt]
    rw [dif_neg (Nat.succ_ne_zero m.val), dif_pos (by omega)]
    exact congrArg z (Fin.ext (by simp))
  have hIntEval (r : ℕ) (P : TrigPoly) :
      (1 / (k : ℝ)) * ∑ i : Fin n, P.eval (xAt r i / Real.sqrt (k : ℝ)) = ∫ x, P.eval x ∂μ r :=
    (integral_tallEmpiricalMeasure hk (fun i => xAt r i / Real.sqrt (k : ℝ))
      (TrigPoly.contDiff_eval P 0).continuous.measurable).symm
  have hIntSub (r : ℕ) (P Q : TrigPoly) :
      (∫ x, (P.eval x - Q.eval x) ∂μ r) = (∫ x, P.eval x ∂μ r) - (∫ x, Q.eval x ∂μ r) := by
    have hMeas : Measurable (fun x => P.eval x - Q.eval x) :=
      (TrigPoly.contDiff_eval P 0).continuous.measurable.sub
        (TrigPoly.contDiff_eval Q 0).continuous.measurable
    erw [integral_tallEmpiricalMeasure hk (fun i => xAt r i / Real.sqrt (k : ℝ)) hMeas]
    rw [← hIntEval r P, ← hIntEval r Q, Finset.sum_sub_distrib, mul_sub]
  have hPsiEq (m : Fin N) :
      dysonPsi (Φ m) k (xAt m.val) =
        (1 / 2 : ℝ) * (∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂μ m.val ∂μ m.val) +
        (1 / 2 : ℝ) * (∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂μ m.val) := by
    unfold dysonPsi
    have hD1 : (1 / (2 * (k : ℝ))) * ∑ i : Fin n, ((Φ m).deriv1.eval (xAt m.val i / Real.sqrt (k : ℝ))) ^ 2 =
        (1 / 2 : ℝ) * ∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂μ m.val := by
      have hMeas : Measurable (fun x => ((Φ_full m.val).deriv1.eval x) ^ 2) :=
        (TrigPoly.contDiff_eval (Φ_full m.val).deriv1 0).continuous.measurable.pow_const 2
      erw [integral_tallEmpiricalMeasure hk (fun i => xAt m.val i / Real.sqrt (k : ℝ)) hMeas]
      dsimp only [Φ]; field_simp [hkR.ne']
    have hD2 : (1 / (2 * (k : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n,
          (Φ m).divDiff (xAt m.val i / Real.sqrt (k : ℝ)) (xAt m.val j / Real.sqrt (k : ℝ)) =
        (1 / 2 : ℝ) * ∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂μ m.val ∂μ m.val := by
      have hInner (x : ℝ) : (∫ y, (Φ_full m.val).divDiff x y ∂μ m.val) =
          (1 / (k : ℝ)) * ∑ j : Fin n, (Φ_full m.val).divDiff x (xAt m.val j / Real.sqrt (k : ℝ)) := by
        refine integral_tallEmpiricalMeasure hk _ ?_
        have hCont : Continuous (fun y : ℝ => (Φ_full m.val).divDiff x y) := by
          unfold TrigPoly.divDiff
          have hF : Continuous (fun q : ℝ × ℝ => (Φ_full m.val).deriv2.eval ((1 - q.2) * x + q.2 * q.1)) :=
            (TrigPoly.contDiff_eval _ 0).continuous.comp
              (((continuous_const.sub continuous_snd).mul continuous_const).add (continuous_snd.mul continuous_fst))
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
        exact hCont.measurable
      simp_rw [hInner]
      have hOuterCont : Continuous (fun x : ℝ => (1 / (k : ℝ)) * ∑ j : Fin n,
          (Φ_full m.val).divDiff x (xAt m.val j / Real.sqrt (k : ℝ))) := by
        have hEach (j : Fin n) :
            Continuous (fun x : ℝ => (Φ_full m.val).divDiff x (xAt m.val j / Real.sqrt (k : ℝ))) := by
          unfold TrigPoly.divDiff
          have hF : Continuous (fun q : ℝ × ℝ => (Φ_full m.val).deriv2.eval ((1 - q.2) * q.1 + q.2 * (xAt m.val j / Real.sqrt (k : ℝ)))) :=
            (TrigPoly.contDiff_eval _ 0).continuous.comp
              (((continuous_const.sub continuous_snd).mul continuous_fst).add (continuous_snd.mul continuous_const))
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
        have hSum : Continuous (fun x : ℝ => ∑ j : Fin n,
            (Φ_full m.val).divDiff x (xAt m.val j / Real.sqrt (k : ℝ))) :=
          continuous_finsetSum Finset.univ fun j _ => hEach j
        exact continuous_const.mul hSum
      erw [integral_tallEmpiricalMeasure hk (fun i => xAt m.val i / Real.sqrt (k : ℝ))
        hOuterCont.measurable]
      rw [← Finset.mul_sum]
      dsimp only [Φ]; field_simp [hkR.ne']
    rw [hD1, hD2]
  -- Now telescope `∑ m : Fin N, (⟨μ (m+1), Φ_m⟩ - ⟨μ m, Φ_m⟩)`!
  have hTele : (∑ m : Fin N, ((∫ x, (Φ_full m.val).eval x ∂μ (m.val + 1)) - (∫ x, (Φ_full m.val).eval x ∂μ m.val))) =
      (∫ x, (Φ_full N).eval x ∂μ N) - (∫ x, (Φ_full 0).eval x ∂μ 0) -
      ∑ m : Fin N, ((∫ x, (Φ_full (m.val + 1)).eval x ∂μ (m.val + 1)) - (∫ x, (Φ_full m.val).eval x ∂μ (m.val + 1))) := by
    have hPair : (∑ m : Fin N, ((∫ x, (Φ_full m.val).eval x ∂μ (m.val + 1)) - (∫ x, (Φ_full m.val).eval x ∂μ m.val))) +
        (∑ m : Fin N, ((∫ x, (Φ_full (m.val + 1)).eval x ∂μ (m.val + 1)) - (∫ x, (Φ_full m.val).eval x ∂μ (m.val + 1)))) =
        ∑ m : Fin N, ((∫ x, (Φ_full (m.val + 1)).eval x ∂μ (m.val + 1)) - (∫ x, (Φ_full m.val).eval x ∂μ m.val)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
    have hFinTele : (∑ m : Fin N, ((∫ x, (Φ_full (m.val + 1)).eval x ∂μ (m.val + 1)) - (∫ x, (Φ_full m.val).eval x ∂μ m.val))) =
        (∫ x, (Φ_full N).eval x ∂μ N) - (∫ x, (Φ_full 0).eval x ∂μ 0) := by
      have hRange : (∑ m : Fin N, ((∫ x, (Φ_full (m.val + 1)).eval x ∂μ (m.val + 1)) - (∫ x, (Φ_full m.val).eval x ∂μ m.val))) =
          ∑ r ∈ Finset.range N, ((∫ x, (Φ_full (r + 1)).eval x ∂μ (r + 1)) - (∫ x, (Φ_full r).eval x ∂μ r)) :=
        (Finset.sum_range (fun r : ℕ => (∫ x, (Φ_full (r + 1)).eval x ∂μ (r + 1)) - (∫ x, (Φ_full r).eval x ∂μ r))).symm
      rw [hRange, Finset.sum_range_sub (fun r => ∫ x, (Φ_full r).eval x ∂μ r) N]
    linarith only [hPair, hFinTele]
  unfold discreteMatytsinJ
  have hStep (m : Fin N) :
      ((1 / (k : ℝ)) * ∑ i : Fin n,
          ((Φ m).eval (z m i / Real.sqrt (k : ℝ)) -
            (Φ m).eval ((if h : m.val = 0 then x₀ else z ⟨m.val - 1, by omega⟩) i / Real.sqrt (k : ℝ))) -
        Δ * dysonPsi (Φ m) k (if h : m.val = 0 then x₀ else z ⟨m.val - 1, by omega⟩)) =
      ((∫ x, (Φ_full m.val).eval x ∂μ (m.val + 1)) - (∫ x, (Φ_full m.val).eval x ∂μ m.val)) -
      (1 / 2 : ℝ) * Δ * (∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂μ m.val ∂μ m.val) -
      (1 / 2 : ℝ) * Δ * (∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂μ m.val) := by
    rw [hPrevEq m, hNextEq m, Finset.sum_sub_distrib, mul_sub, hIntEval (m.val + 1) (Φ m),
      hIntEval m.val (Φ m), hPsiEq m]
    dsimp only [Φ]; ring
  simp_rw [hStep, Finset.sum_sub_distrib, ← Finset.mul_sum, hIntSub]
  rw [Finset.sum_sub_distrib] at hTele
  linarith only [hTele]

private theorem continuous_trigPoly_divDiff {P : ℝ → TrigPoly}
    (hC2 : Continuous (fun p : ℝ × ℝ => (P p.1).deriv2.eval p.2)) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => (P p.1).divDiff p.2.1 p.2.2) := by
  have hArg : Continuous (fun q : (ℝ × (ℝ × ℝ)) × ℝ => (q.1.1, (1 - q.2) * q.1.2.1 + q.2 * q.1.2.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (((continuous_const.sub continuous_snd).mul (continuous_fst.comp (continuous_snd.comp continuous_fst))).add
        (continuous_snd.mul (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  have hF : Continuous (Function.uncurry (fun (p : ℝ × (ℝ × ℝ)) (θ : ℝ) =>
      (P p.1).deriv2.eval ((1 - θ) * p.2.1 + θ * p.2.2))) :=
    (hC2.comp hArg).congr fun ⟨⟨_, _, _⟩, _⟩ => rfl
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0 1

private theorem continuous_fourierCoeffOn {R_per : ℝ} (hRperPos : 0 < R_per)
    {F : ℝ → ℝ → ℝ} (hFC : Continuous (Function.uncurry F)) (n : ℤ) :
      Continuous (fun t : ℝ => AddCircle.fourierCoeffOn (lt_add_of_pos_right (-R_per) (by positivity : 0 < 2 * R_per))
        (fun y => (F t y : ℂ)) n) := by
  simp_rw [AddCircle.fourierCoeffOn_eq_integral]
  refine continuous_const.smul ?_
  have hIn : Continuous (fun p : ℝ × ℝ =>
      AddCircle.fourier (T := (-R_per + 2 * R_per) - -R_per) (-n) (p.2 : AddCircle _) • (F p.1 p.2 : ℂ)) :=
    ((map_continuous (AddCircle.fourier (-n))).comp ((AddCircle.continuous_mk' _).comp continuous_snd)).smul
      (Complex.continuous_ofReal.comp hFC)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIn (-R_per) (-R_per + 2 * R_per)

private theorem continuous_fourierTrigPoly_eval {R_per : ℝ} (hRperPos : 0 < R_per) (K : ℕ)
    {F : ℝ → ℝ → ℝ} (hFC : Continuous (Function.uncurry F)) :
      Continuous (fun p : ℝ × ℝ => (fourierTrigPoly R_per hRperPos (F p.1) K).eval p.2) := by
  haveI : Fact (0 < 2 * R_per) := ⟨by positivity⟩
  have hEq : (fun p : ℝ × ℝ => (fourierTrigPoly R_per hRperPos (F p.1) K).eval p.2) =
      fun p => (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        AddCircle.fourierCoeffOn (lt_add_of_pos_right (-R_per) (by positivity : 0 < 2 * R_per)) (fun y => (F p.1 y : ℂ)) n *
        AddCircle.fourier (T := 2 * R_per) n (p.2 : AddCircle (2 * R_per))).re :=
    funext fun ⟨t, x⟩ => fourierTrigPoly_eval hRperPos (F t) K x
  rw [hEq]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun n _ =>
    ((continuous_fourierCoeffOn hRperPos hFC n).comp continuous_fst).mul
      ((map_continuous (AddCircle.fourier (T := 2 * R_per) n)).comp ((AddCircle.continuous_mk' _).comp continuous_snd)))

private theorem continuous_uncurry_sq {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry fun t x => F t x ^ 2) :=
  (hF.pow 2).congr fun ⟨_, _⟩ => rfl

private def trigPolyMatytsinJ (ν : UnitTime → Measure ℝ) (P Pt : ℝ → TrigPoly) : ℝ :=
  (∫ x, (P 1).eval x ∂ν unitTimeOne) - (∫ x, (P 0).eval x ∂ν unitTimeZero) -
  (∫ s in (0 : ℝ)..1, ∫ x, (Pt s).eval x ∂ν (clampUnitTime s)) -
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, (P t).divDiff x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ((P t).deriv1.eval x) ^ 2 ∂ν (clampUnitTime t))

set_option maxHeartbeats 6500000 in
private theorem trigPolyMatytsinJ_sub_abs_le {L M R_s Bφ η_F ε : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    (hM : M = L ^ (3 / 2 : ℝ)) (hM0 : 0 < M) (hBφ0 : 0 ≤ Bφ)
    (hηFPos : 0 < η_F) (hηF1 : η_F ≤ 1) (hε : 0 < ε)
    (hηFBnd : η_F ≤ (ε / 8) / (6 * (M + 1) * (M + Bφ + 1)))
    (hSuppν : ∀ t : UnitTime, ν t (Icc (-R_s) R_s)ᶜ = 0)
    {ψ : ℝ → ℝ → ℝ} {P Pt : ℝ → TrigPoly}
    (hψCD : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (ψ t))
    (hψDtCD : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (fun x => deriv (fun s => ψ s x) t))
    (hψCont1 : Continuous (Function.uncurry fun t => deriv (ψ t)))
    (hψCont2 : Continuous (Function.uncurry fun t => deriv (deriv (ψ t))))
    (hψContT : Continuous (Function.uncurry fun t x => deriv (fun s => ψ s x) t))
    (hPCont1 : Continuous (fun p : ℝ × ℝ => (P p.1).deriv1.eval p.2))
    (hPtCont : Continuous (fun p : ℝ × ℝ => (Pt p.1).eval p.2))
    (hPContDD : Continuous (fun p : ℝ × (ℝ × ℝ) => (P p.1).divDiff p.2.1 p.2.2))
    (hψBnd1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |deriv (ψ t) x| ≤ Bφ)
    (hFClose0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-R_s) R_s, |(P t).eval x - ψ t x| ≤ η_F)
    (hFClose1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-R_s) R_s, |(P t).deriv1.eval x - deriv (ψ t) x| ≤ η_F)
    (hFCloseT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-R_s) R_s, |(Pt t).eval x - deriv (fun s => ψ s x) t| ≤ η_F)
    (hFCloseDD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, x ∈ Icc (-R_s) R_s → y ∈ Icc (-R_s) R_s →
      |(P t).divDiff x y - divDiffSpatial ψ t x y| ≤ η_F) :
    |trigPolyMatytsinJ ν P Pt - matytsinDualJ ν ψ| ≤ ε / 8 := by
  have hFin (u : UnitTime) : IsFiniteMeasure (ν u) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
  have hTotR (u : UnitTime) : (ν u).real univ = M := by
    rw [measureReal_def, hReg.total, ← hM, ENNReal.toReal_ofReal hM0.le]
  have hMemAE (u : UnitTime) : ∀ᵐ x ∂ν u, x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν u
  have hSliceAE {f₁ f₂ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (u : UnitTime)
      (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
      (hPt : ∀ x ∈ Icc (-R_s) R_s, |f₁ x - f₂ x| ≤ C) :
      |(∫ x, f₁ x ∂ν u) - (∫ x, f₂ x ∂ν u)| ≤ M * C := by
    haveI := hFin u
    have hInt {g : ℝ → ℝ} (hg : Continuous g) : Integrable g (ν u) := by
      obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn (s := Icc (-R_s) R_s)
      exact (integrable_const (max Bg 0)).mono' hg.aestronglyMeasurable
        ((hMemAE u).mono fun x hx => (hBg x hx).trans (le_max_left _ 0))
    rw [← integral_sub (hInt hf₁) (hInt hf₂)]
    calc |∫ x, (f₁ x - f₂ x) ∂ν u|
        ≤ ∫ x, |f₁ x - f₂ x| ∂ν u := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν u) (fun x => f₁ x - f₂ x)
      _ ≤ ∫ _, C ∂ν u := integral_mono_ae ((hInt hf₁).sub (hInt hf₂)).abs (integrable_const C) ((hMemAE u).mono hPt)
      _ = M * C := by rw [integral_const, smul_eq_mul, hTotR u]
  have hE1 : |(∫ x, (P 1).eval x ∂ν unitTimeOne) - (∫ x, ψ 1 x ∂ν unitTimeOne)| ≤ M * η_F :=
    hSliceAE hηFPos.le unitTimeOne (TrigPoly.contDiff_eval _ 0).continuous (hψCD 1).continuous (hFClose0 1 ⟨zero_le_one, le_rfl⟩)
  have hE0 : |(∫ x, (P 0).eval x ∂ν unitTimeZero) - (∫ x, ψ 0 x ∂ν unitTimeZero)| ≤ M * η_F :=
    hSliceAE hηFPos.le unitTimeZero (TrigPoly.contDiff_eval _ 0).continuous (hψCD 0).continuous (hFClose0 0 ⟨le_rfl, zero_le_one⟩)
  have hET : |(∫ s in (0 : ℝ)..1, ∫ x, (Pt s).eval x ∂ν (clampUnitTime s)) -
      (∫ s in (0 : ℝ)..1, ∫ x, deriv (fun r => ψ r x) s ∂ν (clampUnitTime s))| ≤ M * η_F := by
    have hC1 := continuous_integral_of_regularLimit hL hReg (F := fun s x => (Pt s).eval x) hPtCont
    have hC2 := continuous_integral_of_regularLimit hL hReg (F := fun s x => deriv (fun r => ψ r x) s) hψContT
    rw [← intervalIntegral.integral_sub (hC1.intervalIntegrable 0 1) (hC2.intervalIntegrable 0 1)]
    calc |∫ s in (0 : ℝ)..1, _| ≤ ∫ s in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M * η_F) := intervalIntegral.integral_mono_on zero_le_one
          ((hC1.sub hC2).abs.intervalIntegrable 0 1) intervalIntegrable_const fun s hs =>
            hSliceAE hηFPos.le (clampUnitTime s) (TrigPoly.contDiff_eval _ 0).continuous (hψDtCD s).continuous (hFCloseT s hs)
      _ = M * η_F := by simp
  have hψContDD : Continuous (fun p : ℝ × (ℝ × ℝ) => divDiffSpatial ψ p.1 p.2.1 p.2.2) := by
    have hEq : (fun p : ℝ × (ℝ × ℝ) => divDiffSpatial ψ p.1 p.2.1 p.2.2) =
        fun p => ∫ θ in (0 : ℝ)..1, deriv (deriv (ψ p.1)) (p.2.2 + θ * (p.2.1 - p.2.2)) :=
      funext fun ⟨t, x, y⟩ => divDiffSpatial_eq_integral ((hψCD t).of_le (WithTop.coe_le_coe.mpr le_top)) x y
    rw [hEq]
    have hArg : Continuous (fun q : (ℝ × (ℝ × ℝ)) × ℝ =>
        (q.1.1, q.1.2.2 + q.2 * (q.1.2.1 - q.1.2.2))) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).add
          (continuous_snd.mul ((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
    have hF : Continuous (Function.uncurry (fun (r : ℝ × (ℝ × ℝ)) (θ : ℝ) =>
        deriv (deriv (ψ r.1)) (r.2.2 + θ * (r.2.1 - r.2.2)))) :=
      (hψCont2.comp hArg).congr fun ⟨_, _⟩ => rfl
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have hEDD : |(∫ t in (0 : ℝ)..1, ∫ x, ∫ y, (P t).divDiff x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
      (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))| ≤ M ^ 2 * η_F := by
    have hC1 := continuous_double_integral_of_regularLimit hL hReg (F := fun t x y => (P t).divDiff x y) hPContDD
    have hC2 := continuous_double_integral_of_regularLimit hL hReg (F := fun t x y => divDiffSpatial ψ t x y) hψContDD
    rw [← intervalIntegral.integral_sub (hC1.intervalIntegrable 0 1) (hC2.intervalIntegrable 0 1)]
    calc |∫ t in (0 : ℝ)..1, _| ≤ ∫ t in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M ^ 2 * η_F) := by
          refine intervalIntegral.integral_mono_on zero_le_one ((hC1.sub hC2).abs.intervalIntegrable 0 1)
            intervalIntegrable_const fun t ht => ?_
          haveI := hFin (clampUnitTime t)
          have hProdAE : ∀ᵐ p : ℝ × ℝ ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t)),
              p.1 ∈ Icc (-R_s) R_s ∧ p.2 ∈ Icc (-R_s) R_s :=
            (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
              ((hMemAE _).mono fun x hx => (hMemAE _).mono fun y hy => ⟨hx, hy⟩)
          have hIntP {F : ℝ × ℝ → ℝ} (hFC : Continuous F) : Integrable F ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) := by
            obtain ⟨BF, hBF⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFC.continuousOn
              (s := Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s)
            exact (integrable_const (max BF 0)).mono' hFC.aestronglyMeasurable
              (hProdAE.mono fun p hp => (hBF p hp).trans (le_max_left _ 0))
          have hI1 : Integrable (fun p : ℝ × ℝ => (P t).divDiff p.1 p.2)
              ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) :=
            hIntP ((hPContDD.comp ((continuous_const (y := t)).prodMk continuous_id)).congr fun ⟨_, _⟩ => rfl)
          have hI2 : Integrable (fun p : ℝ × ℝ => divDiffSpatial ψ t p.1 p.2)
              ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) :=
            hIntP ((hψContDD.comp ((continuous_const (y := t)).prodMk continuous_id)).congr fun ⟨_, _⟩ => rfl)
          rw [← integral_prod _ hI1, ← integral_prod _ hI2, ← integral_sub hI1 hI2]
          calc |∫ p : ℝ × ℝ, ((P t).divDiff p.1 p.2 - divDiffSpatial ψ t p.1 p.2) ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t))|
              ≤ ∫ p : ℝ × ℝ, |(P t).divDiff p.1 p.2 - divDiffSpatial ψ t p.1 p.2| ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t)) := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (μ := (ν (clampUnitTime t)).prod (ν (clampUnitTime t)))
                  (fun p : ℝ × ℝ => (P t).divDiff p.1 p.2 - divDiffSpatial ψ t p.1 p.2)
            _ ≤ ∫ _, η_F ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t)) :=
                integral_mono_ae (hI1.sub hI2).abs (integrable_const η_F) (hProdAE.mono fun ⟨x, y⟩ ⟨hx, hy⟩ => hFCloseDD t ht x y hx hy)
            _ = M ^ 2 * η_F := by
                rw [integral_const, smul_eq_mul, measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
                  hReg.total, ← hM, ← ENNReal.ofReal_mul hM0.le, ENNReal.toReal_ofReal (mul_nonneg hM0.le hM0.le), sq]
      _ = M ^ 2 * η_F := by simp
  have hESq : |(∫ t in (0 : ℝ)..1, ∫ x, ((P t).deriv1.eval x) ^ 2 ∂ν (clampUnitTime t)) -
      (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t))| ≤ M * ((2 * Bφ + η_F) * η_F) := by
    have hC1 := continuous_integral_of_regularLimit hL hReg (F := fun t x => ((P t).deriv1.eval x) ^ 2) (continuous_uncurry_sq (F := fun t x => (P t).deriv1.eval x) hPCont1)
    have hC2 := continuous_integral_of_regularLimit hL hReg (F := fun t x => (deriv (ψ t) x) ^ 2) (continuous_uncurry_sq (F := fun t x => deriv (ψ t) x) hψCont1)
    rw [← intervalIntegral.integral_sub (hC1.intervalIntegrable 0 1) (hC2.intervalIntegrable 0 1)]
    calc |∫ t in (0 : ℝ)..1, _| ≤ ∫ t in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (M * ((2 * Bφ + η_F) * η_F)) := intervalIntegral.integral_mono_on zero_le_one
          ((hC1.sub hC2).abs.intervalIntegrable 0 1) intervalIntegrable_const fun t ht =>
            hSliceAE (by positivity) (clampUnitTime t) ((TrigPoly.contDiff_eval _ 0).continuous.pow 2)
              ((hψCont1.comp (continuous_const.prodMk continuous_id)).pow 2) fun x hx => by
                have hEq : ((P t).deriv1.eval x) ^ 2 - (deriv (ψ t) x) ^ 2 =
                    ((P t).deriv1.eval x + deriv (ψ t) x) * ((P t).deriv1.eval x - deriv (ψ t) x) := by ring
                rw [hEq, abs_mul]
                have hSum : |(P t).deriv1.eval x + deriv (ψ t) x| ≤ 2 * Bφ + η_F := by
                  have h1 : |(P t).deriv1.eval x| ≤ Bφ + η_F := by
                    have := abs_sub_abs_le_abs_sub ((P t).deriv1.eval x) (deriv (ψ t) x)
                    linarith [hψBnd1 t ht x, hFClose1 t ht x hx]
                  exact (abs_add_le _ _).trans (by linarith [hψBnd1 t ht x])
                exact mul_le_mul hSum (hFClose1 t ht x hx) (abs_nonneg _) (by linarith)
      _ = M * ((2 * Bφ + η_F) * η_F) := by simp
  have hTri : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ, |x₁ - x₂ - x₃ - (1 / 2) * x₄ - (1 / 2) * x₅| ≤
      |x₁| + |x₂| + |x₃| + (1 / 2) * |x₄| + (1 / 2) * |x₅| := fun x₁ x₂ x₃ x₄ x₅ => by
    have h1 := abs_sub (x₁ - x₂ - x₃ - (1 / 2) * x₄) ((1 / 2) * x₅)
    have h2 := abs_sub (x₁ - x₂ - x₃) ((1 / 2) * x₄)
    have h3 := abs_sub (x₁ - x₂) x₃
    have h4 := abs_sub x₁ x₂
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
    linarith only [h1, h2, h3, h4]
  have hSumLe : M * η_F + M * η_F + M * η_F + (1 / 2 : ℝ) * (M ^ 2 * η_F) + (1 / 2 : ℝ) * (M * ((2 * Bφ + η_F) * η_F)) ≤ ε / 8 := by
    have hCoef : 3 * M + M ^ 2 / 2 + M * Bφ + M / 2 ≤ 6 * (M + 1) * (M + Bφ + 1) := by nlinarith [hM0, hBφ0]
    have hQuad : M * η_F ^ 2 ≤ M * η_F := mul_le_mul_of_nonneg_left (by nlinarith [hηFPos, hηF1]) hM0.le
    have hLin : (3 * M + M ^ 2 / 2 + M * Bφ + M / 2) * η_F ≤ ε / 8 := by
      have h1 : (3 * M + M ^ 2 / 2 + M * Bφ + M / 2) * η_F ≤
          6 * (M + 1) * (M + Bφ + 1) * ((ε / 8) / (6 * (M + 1) * (M + Bφ + 1))) :=
        mul_le_mul hCoef hηFBnd hηFPos.le (by positivity)
      have h2 : 6 * (M + 1) * (M + Bφ + 1) * ((ε / 8) / (6 * (M + 1) * (M + Bφ + 1))) = ε / 8 := by
        field_simp [(by positivity : (M + 1) ≠ 0), (by positivity : M + Bφ + 1 ≠ 0)]
      linarith only [h1, h2]
    linarith only [hQuad, hLin]
  have hRe : trigPolyMatytsinJ ν P Pt - matytsinDualJ ν ψ =
      ((∫ x, (P 1).eval x ∂ν unitTimeOne) - (∫ x, ψ 1 x ∂ν unitTimeOne)) -
      ((∫ x, (P 0).eval x ∂ν unitTimeZero) - (∫ x, ψ 0 x ∂ν unitTimeZero)) -
      ((∫ s in (0 : ℝ)..1, ∫ x, (Pt s).eval x ∂ν (clampUnitTime s)) -
       (∫ s in (0 : ℝ)..1, ∫ x, deriv (fun r => ψ r x) s ∂ν (clampUnitTime s))) -
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..1, ∫ x, ∫ y, (P t).divDiff x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
       (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) -
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..1, ∫ x, ((P t).deriv1.eval x) ^ 2 ∂ν (clampUnitTime t)) -
       (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t))) := by
    unfold trigPolyMatytsinJ matytsinDualJ
    ring
  rw [hRe]
  exact (hTri _ _ _ _ _).trans (by linarith only [hE1, hE0, hET, hEDD, hESq, hSumLe])

set_option maxHeartbeats 12000000 in
private theorem trigPolyDiscreteMatytsinJ_sub_abs_le {L R_s C_h B_K ω_max ε δ_DD δ_Sq : ℝ}
    {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ} (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    (hRsPos : 0 < R_s) (hChPos : 0 < C_h) (hBKPos : 0 < B_K) (hωmax0 : 0 ≤ ω_max)
    (hε : 0 < ε) (hδDD : 0 < δ_DD) (hδSq : 0 < δ_Sq)
    (hSuppν : ∀ t : UnitTime, ν t (Icc (-R_s) R_s)ᶜ = 0)
    (hHolder : ∀ s t : UnitTime, TallTailApprox (C_h * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ))
      (fun z => (ν s).real (Ici z)) (fun z => (ν t).real (Ici z)))
    {N : ℕ} (hN2 : 2 ≤ N) (hNRPos : 0 < (N : ℝ))
    (hNδDD : 1 / δ_DD < (N : ℝ)) (hNδSq : 1 / δ_Sq < (N : ℝ))
    (hN4Lt : let M : ℝ := L ^ (3 / 2 : ℝ)
      let C_tK : ℝ := (6 * B_K + 2 * (ω_max * B_K) * (M + 2 * (R_s + C_h + 1))) * C_h
      (24 * C_tK / ε) ^ 3 < (N : ℝ))
    {P Pt : ℝ → TrigPoly}
    (hPtCont : Continuous (fun p : ℝ × ℝ => (Pt p.1).eval p.2))
    (hTemporalFTC : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∀ x : ℝ,
      (P t₂).eval x - (P t₁).eval x = ∫ s in t₁..t₂, (Pt s).eval x)
    (hNormPt0 : ∀ t ∈ Icc (0 : ℝ) 1, (Pt t).norm0 ≤ B_K)
    (hNormPt1 : ∀ t ∈ Icc (0 : ℝ) 1, (Pt t).deriv1.norm0 ≤ ω_max * B_K)
    (hgDD_cont : Continuous (fun t : ℝ => ∫ x, ∫ y, (P t).divDiff x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)))
    (hgSq_cont : Continuous (fun t : ℝ => ∫ x, ((P t).deriv1.eval x) ^ 2 ∂ν (clampUnitTime t)))
    (hUCDD : let g_DD (t : ℝ) := ∫ x, ∫ y, (P t).divDiff x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist s t < δ_DD → dist (g_DD s) (g_DD t) < ε / 24)
    (hUCSq : let g_Sq (t : ℝ) := ∫ x, ((P t).deriv1.eval x) ^ 2 ∂ν (clampUnitTime t)
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist s t < δ_Sq → dist (g_Sq s) (g_Sq t) < ε / 24) :
    let Φ_full (r : ℕ) : TrigPoly := P ((r : ℝ) / (N : ℝ))
    let νAt (r : ℕ) : Measure ℝ := ν (clampUnitTime ((r : ℝ) / (N : ℝ)))
    let J_disc_ν : ℝ :=
      (∫ x, (Φ_full N).eval x ∂νAt N) - (∫ x, (Φ_full 0).eval x ∂νAt 0) -
      (∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1)) -
      (1 / 2 : ℝ) * (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂νAt m.val ∂νAt m.val) -
      (1 / 2 : ℝ) * (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂νAt m.val)
    |J_disc_ν - trigPolyMatytsinJ ν P Pt| ≤ ε / 8 := by
  intro Φ_full νAt J_disc_ν
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  let C_tK : ℝ := (6 * B_K + 2 * (ω_max * B_K) * (M + 2 * (R_s + C_h + 1))) * C_h
  have hCtK0 : 0 ≤ C_tK := by dsimp only [C_tK]; positivity
  let g_DD (t : ℝ) : ℝ := ∫ x, ∫ y, (P t).divDiff x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)
  let g_Sq (t : ℝ) : ℝ := ∫ x, ((P t).deriv1.eval x) ^ 2 ∂ν (clampUnitTime t)
  have hFin (u : UnitTime) : IsFiniteMeasure (ν u) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
  have hMemAE (u : UnitTime) : ∀ᵐ x ∂ν u, x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν u
  have hEndN : Φ_full N = P 1 := by dsimp only [Φ_full]; rw [div_self hNRPos.ne']
  have hEnd0 : Φ_full 0 = P 0 := by dsimp only [Φ_full]; simp
  have hνN : νAt N = ν unitTimeOne := by dsimp only [νAt]; rw [div_self hNRPos.ne', clampUnitTime_of_one_le le_rfl]
  have hν0 : νAt 0 = ν unitTimeZero := by dsimp only [νAt]; simp [clampUnitTime_of_le_zero le_rfl]
  -- Helper: Riemann sum splitting `[0, 1] = ⋃_{m : Fin N} [m/N, (m+1)/N]`
  have hSplit01 {f : ℝ → ℝ} (hf : Continuous f) :
      (∫ t in (0 : ℝ)..1, f t) = ∑ m : Fin N, ∫ t in ((m.val : ℝ) / (N : ℝ))..(((m.val + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
    have hInd : ∀ r : ℕ, (∫ t in (0 : ℝ)..((r : ℝ) / (N : ℝ)), f t) =
        ∑ j ∈ Finset.range r, ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable (μ := volume) 0 ((r : ℝ) / (N : ℝ)))
          (hf.intervalIntegrable (μ := volume) ((r : ℝ) / (N : ℝ)) (((r + 1 : ℕ) : ℝ) / (N : ℝ)))).symm
    have hAtN := hInd N
    rw [div_self hNRPos.ne', Finset.sum_range] at hAtN
    exact hAtN
  -- 1. Time-derivative term error `≤ ε / 24`
  have hTimeErr : |(∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1)) -
      (∫ s in (0 : ℝ)..1, ∫ x, (Pt s).eval x ∂ν (clampUnitTime s))| ≤ ε / 24 := by
    have hC_s := continuous_integral_of_regularLimit hL hReg (F := fun s x => (Pt s).eval x) hPtCont
    rw [hSplit01 hC_s, ← Finset.sum_sub_distrib]
    have hEachM (m : Fin N) :
        |(∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1)) -
         (∫ s in ((m.val : ℝ) / (N : ℝ))..(((m.val + 1 : ℕ) : ℝ) / (N : ℝ)), ∫ x, (Pt s).eval x ∂ν (clampUnitTime s))| ≤
        (1 / (N : ℝ)) * (ε / 24) := by
      let t₁ : ℝ := (m.val : ℝ) / (N : ℝ)
      let t₂ : ℝ := ((m.val + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht12 : t₁ ≤ t₂ := div_le_div_of_nonneg_right (by push_cast; linarith) hNRPos.le
      have hWidth : t₂ - t₁ = 1 / (N : ℝ) := by dsimp only [t₁, t₂]; push_cast; field_simp [hNRPos.ne']; ring
      -- Rewrite LHS by `fourierTrigPoly_spatialMoll_time_sub` + Fubini!
      have hSubInt : (∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1)) =
          ∫ s in t₁..t₂, ∫ x, (Pt s).eval x ∂νAt (m.val + 1) := by
        have hPtEq (x : ℝ) : (Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x =
            ∫ s in t₁..t₂, (Pt s).eval x :=
          hTemporalFTC t₁ t₂ ht12 x
        simp_rw [hPtEq, intervalIntegral.integral_of_le ht12]
        haveI := hFin (clampUnitTime t₂)
        haveI : IsFiniteMeasure (volume.restrict (Ioc t₁ t₂)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hIntP : Integrable (fun q : ℝ × ℝ => (Pt q.2).eval q.1) ((νAt (m.val + 1)).prod (volume.restrict (Ioc t₁ t₂))) := by
          have hPtSwap : Continuous (fun q : ℝ × ℝ => (Pt q.2).eval q.1) :=
            Continuous.comp (g := fun q : ℝ × ℝ => (Pt q.1).eval q.2)
              (f := Prod.swap) hPtCont continuous_swap
          refine (integrable_const B_K).mono' hPtSwap.aestronglyMeasurable ?_
          rw [show (νAt (m.val + 1)).prod (volume.restrict (Ioc t₁ t₂)) =
            ((νAt (m.val + 1)).prod volume).restrict ((univ : Set ℝ) ×ˢ Ioc t₁ t₂) by
              rw [← Measure.prod_restrict, Measure.restrict_univ]]
          exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)).mono fun ⟨x, s⟩ hs => by
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hs.2.1.le, hs.2.2.trans ((div_le_one hNRPos).mpr (by exact_mod_cast m.isLt))⟩
            rw [Real.norm_eq_abs]; exact ((Pt s).abs_eval_le x).trans (hNormPt0 s hs01)
        exact integral_integral_swap (f := fun x s => (Pt s).eval x) hIntP
      rw [hSubInt]
      have hI1 : IntervalIntegrable (fun s => ∫ x, (Pt s).eval x ∂νAt (m.val + 1)) volume t₁ t₂ := by
        have hCont : Continuous (fun s => ∫ x, (Pt s).eval x ∂νAt (m.val + 1)) := by
          haveI := hFin (clampUnitTime t₂)
          rw [continuous_iff_continuousAt]; intro s₀
          obtain ⟨B_loc, hBloc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hPtCont.continuousOn
            (s := Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (-R_s) R_s)
          refine continuousAt_of_dominated (μ := νAt (m.val + 1)) (F := fun s x => (Pt s).eval x)
            (bound := fun _ => max B_loc 0)
            (Eventually.of_forall fun s => (TrigPoly.contDiff_eval (Pt s) 0).continuous.aestronglyMeasurable)
            ?_ (integrable_const _) (ae_of_all _ fun x =>
              (Continuous.comp (g := fun q : ℝ × ℝ => (Pt q.1).eval q.2)
                (f := fun s : ℝ => (s, x)) hPtCont
                (continuous_id.prodMk continuous_const)).continuousAt)
          filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
          refine (hMemAE _).mono fun x hx => ?_
          have hsI : s ∈ Icc (s₀ - 1) (s₀ + 1) := by have := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hs); exact ⟨by linarith, by linarith⟩
          exact (hBloc (s, x) ⟨hsI, hx⟩).trans (le_max_left _ 0)
        exact hCont.intervalIntegrable t₁ t₂
      rw [← intervalIntegral.integral_sub hI1 (hC_s.intervalIntegrable t₁ t₂)]
      calc |∫ s in t₁..t₂, _| ≤ ∫ s in t₁..t₂, |_| := intervalIntegral.abs_integral_le_integral_abs ht12
        _ ≤ ∫ _ in t₁..t₂, (ε / 24) := by
            refine intervalIntegral.integral_mono_on ht12 (hI1.sub (hC_s.intervalIntegrable t₁ t₂)).abs intervalIntegrable_const fun s hs => ?_
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hs.1, hs.2.trans ((div_le_one hNRPos).mpr (by exact_mod_cast m.isLt))⟩
            have ht201 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast m.isLt)⟩
            let θ_h : ℝ := C_h * |(clampUnitTime s : ℝ) - (clampUnitTime t₂ : ℝ)| ^ (1 / 3 : ℝ)
            have hθh0 : 0 ≤ θ_h := mul_nonneg hChPos.le (Real.rpow_nonneg (abs_nonneg _) _)
            have hDistLe : |(clampUnitTime s : ℝ) - (clampUnitTime t₂ : ℝ)| ≤ 1 / (N : ℝ) := by
              rw [clampUnitTime_eq hs01, clampUnitTime_eq ht201, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
              linarith only [hs.1, hWidth]
            have hθLe : θ_h ≤ C_h * (1 / (N : ℝ)) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hDistLe (by norm_num)) hChPos.le
            have hθCh : θ_h ≤ C_h := by
              have h1 : (1 / (N : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) (by rw [div_le_one hNRPos]; exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
              nlinarith [hChPos, hθLe]
            have hEst := abs_integral_sub_le_of_tallTailApprox hM0 hRsPos hθh0 hBKPos.le (mul_nonneg hωmax0 hBKPos.le)
              (hReg.total _) (hReg.total _) (hSuppν _) (hHolder (clampUnitTime t₂) (clampUnitTime s))
              (fun x => TrigPoly.hasDerivAt_eval (Pt s) x) (TrigPoly.contDiff_eval (Pt s).deriv1 0).continuous
              (fun x => ((Pt s).abs_eval_le x).trans (hNormPt0 s hs01))
              (fun x => ((Pt s).deriv1.abs_eval_le x).trans (hNormPt1 s hs01))
            have hMon : (6 * B_K + 2 * (ω_max * B_K) * (M + 2 * (R_s + θ_h + 1))) * θ_h ≤
                C_tK * (1 / (N : ℝ)) ^ (1 / 3 : ℝ) := by
              dsimp only [C_tK]
              have hA : 6 * B_K + 2 * (ω_max * B_K) * (M + 2 * (R_s + θ_h + 1)) ≤
                  6 * B_K + 2 * (ω_max * B_K) * (M + 2 * (R_s + C_h + 1)) := by
                have hCoeffNN : 0 ≤ 2 * (ω_max * B_K) := by positivity
                nlinarith only [hCoeffNN, hθCh]
              have hB := mul_le_mul hA hθLe hθh0 (by positivity)
              linarith only [hB, show (6 * B_K + 2 * (ω_max * B_K) * (M + 2 * (R_s + C_h + 1))) * (C_h * (1 / (N : ℝ)) ^ (1 / 3 : ℝ)) =
                (6 * B_K + 2 * (ω_max * B_K) * (M + 2 * (R_s + C_h + 1))) * C_h * (1 / (N : ℝ)) ^ (1 / 3 : ℝ) by ring]
            have hSmall : C_tK * (1 / (N : ℝ)) ^ (1 / 3 : ℝ) ≤ ε / 24 := by
              have hPowLt : 24 * C_tK / ε < (N : ℝ) ^ (1 / 3 : ℝ) := by
                have h1 : ((24 * C_tK / ε) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
                  Real.rpow_lt_rpow (by positivity)
                    (by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hN4Lt) (by norm_num)
                rw [← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
              have hPosN13 : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hNRPos _
              rw [one_div, Real.inv_rpow hNRPos.le, mul_inv_le_iff₀ hPosN13]
              have hMul := mul_lt_mul_of_pos_left hPowLt (by positivity : 0 < ε / 24)
              have hEq : ε / 24 * (24 * C_tK / ε) = C_tK := by field_simp [hε.ne']
              linarith only [hMul, hEq]
            exact hEst.trans (hMon.trans hSmall)
        _ = (1 / (N : ℝ)) * (ε / 24) := by rw [intervalIntegral.integral_const, smul_eq_mul, hWidth]
    calc |∑ m : Fin N, _| ≤ ∑ m : Fin N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, ((1 / (N : ℝ)) * (ε / 24)) := Finset.sum_le_sum fun m _ => hEachM m
      _ = ε / 24 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNRPos.ne']
  -- 2. Left Riemann sum error for `g_DD` and `g_Sq` (`≤ ε / 24` each!)
  have hRiem {g : ℝ → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) (hNδ : 1 / δ < (N : ℝ))
      (hUC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist s t < δ → dist (g s) (g t) < ε / 24) :
      |(1 / (N : ℝ)) * (∑ m : Fin N, g ((m.val : ℝ) / (N : ℝ))) - (∫ t in (0 : ℝ)..1, g t)| ≤ ε / 24 := by
    rw [hSplit01 hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hInvLt : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNRPos]
      have := (div_lt_iff₀ hδ).mp hNδ; linarith only [this]
    calc |∑ m : Fin N, _| ≤ ∑ m : Fin N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, ((1 / (N : ℝ)) * (ε / 24)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          let t₁ : ℝ := (m.val : ℝ) / (N : ℝ)
          let t₂ : ℝ := ((m.val + 1 : ℕ) : ℝ) / (N : ℝ)
          have ht12 : t₁ ≤ t₂ := div_le_div_of_nonneg_right (by push_cast; linarith) hNRPos.le
          have hW : t₂ - t₁ = 1 / (N : ℝ) := by dsimp only [t₁, t₂]; push_cast; field_simp [hNRPos.ne']; ring
          have hCst : (1 / (N : ℝ)) * g t₁ = ∫ _ in t₁..t₂, g t₁ := by rw [intervalIntegral.integral_const, smul_eq_mul, hW]
          rw [hCst, ← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable t₁ t₂)]
          calc |∫ t in t₁..t₂, (g t₁ - g t)|
              ≤ ∫ t in t₁..t₂, |g t₁ - g t| := intervalIntegral.abs_integral_le_integral_abs ht12
            _ ≤ ∫ _ in t₁..t₂, (ε / 24) := by
                refine intervalIntegral.integral_mono_on ht12 ((intervalIntegrable_const (c := g t₁)).sub (hg.intervalIntegrable t₁ t₂)).abs
                  intervalIntegrable_const fun t ht => ?_
                have ht101 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast m.isLt.le)⟩
                have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht101.1.trans ht.1, ht.2.trans ((div_le_one hNRPos).mpr (by exact_mod_cast m.isLt))⟩
                have hDist : dist t₁ t < δ := by
                  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
                  exact (by linarith only [ht.2, hW] : t - t₁ ≤ 1 / (N : ℝ)).trans_lt hInvLt
                simpa only [Real.dist_eq] using (hUC t₁ ht101 t ht01 hDist).le
            _ = (1 / (N : ℝ)) * (ε / 24) := by rw [intervalIntegral.integral_const, smul_eq_mul, hW]
      _ = ε / 24 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNRPos.ne']
  have hDDErr := hRiem hgDD_cont hδDD hNδDD hUCDD
  have hSqErr := hRiem hgSq_cont hδSq hNδSq hUCSq
  dsimp only [J_disc_ν, trigPolyMatytsinJ]
  rw [hEndN, hEnd0, hνN, hν0]
  have hEqDiff :
      ((∫ x, (P 1).eval x ∂ν unitTimeOne) - (∫ x, (P 0).eval x ∂ν unitTimeZero) -
       (∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1)) -
       (1 / 2 : ℝ) * (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂νAt m.val ∂νAt m.val) -
       (1 / 2 : ℝ) * (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂νAt m.val)) -
      ((∫ x, (P 1).eval x ∂ν unitTimeOne) - (∫ x, (P 0).eval x ∂ν unitTimeZero) -
       (∫ s in (0 : ℝ)..1, ∫ x, (Pt s).eval x ∂ν (clampUnitTime s)) -
       (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, g_DD t) - (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, g_Sq t)) =
      -((∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1)) -
        (∫ s in (0 : ℝ)..1, ∫ x, (Pt s).eval x ∂ν (clampUnitTime s))) -
      (1 / 2 : ℝ) * ((1 / (N : ℝ)) * (∑ m : Fin N, g_DD ((m.val : ℝ) / (N : ℝ))) - (∫ t in (0 : ℝ)..1, g_DD t)) -
      (1 / 2 : ℝ) * ((1 / (N : ℝ)) * (∑ m : Fin N, g_Sq ((m.val : ℝ) / (N : ℝ))) - (∫ t in (0 : ℝ)..1, g_Sq t)) := by
    dsimp only [g_DD, g_Sq, Φ_full, νAt]; ring
  change |_ - ((∫ x, (P 1).eval x ∂ν unitTimeOne) - (∫ x, (P 0).eval x ∂ν unitTimeZero) -
    (∫ s in (0 : ℝ)..1, ∫ x, (Pt s).eval x ∂ν (clampUnitTime s)) -
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, g_DD t) - (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, g_Sq t))| ≤ ε / 8
  rw [hEqDiff]
  have hTri : ∀ a b c : ℝ, |-a - (1 / 2) * b - (1 / 2) * c| ≤ |a| + (1 / 2) * |b| + (1 / 2) * |c| := fun a b c => by
    have h1 := abs_sub (-a - (1 / 2) * b) ((1 / 2) * c)
    have h2 := abs_sub (-a) ((1 / 2) * b)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
    rw [abs_neg] at h2
    linarith only [h1, h2]
  exact (hTri _ _ _).trans (by linarith only [hTimeErr, hDDErr, hSqErr, hε])

set_option maxHeartbeats 20000000 in
/-- **Theorem 3A**: For any `TallBridgeRegularLimit L G H ν`, any `SmoothCompactTest φ`, and any `ε > 0`,
there exist a time mesh `N ≥ 2`, trigonometric polynomials `Φ : Fin N → TrigPoly`, and a spatial
Lévy tolerance `η > 0` such that:
1. `∑ m : Fin N, dysonOneStepErr M (1/N) (Φ m) ≤ ε / 4`, and
2. Every discrete path `z` staying `5 * η`-close to `ν` at every mesh time satisfies
   `matytsinDualJ ν φ - ε / 2 ≤ discreteMatytsinJ (1/N) Φ x₀ z`. -/
theorem exists_discreteMatytsinJ_lower_of_approx {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) {ε : ℝ} (hε : 0 < ε) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    ∃ (N : ℕ) (hN : 2 ≤ N) (Φ : Fin N → TrigPoly) (η : ℝ), 0 < η ∧
      (∑ m : Fin N, dysonOneStepErr M (1 / (N : ℝ)) (Φ m)) ≤ ε / 4 ∧
      ∀ {k n : ℕ}, 0 < k → (n : ℝ) = M * (k : ℝ) →
        ∀ (x₀ : Fin n → ℝ) (z : Fin N → Fin n → ℝ),
          TallTailApprox (5 * η) (tallEmpiricalTail k (fun i => x₀ i / Real.sqrt (k : ℝ)))
            (fun r => (ν unitTimeZero).real (Ici r)) →
          (∀ m : Fin N, TallTailApprox (5 * η) (tallEmpiricalTail k (fun i => z m i / Real.sqrt (k : ℝ)))
            (fun r => (ν (clampUnitTime (((m.val + 1 : ℕ) : ℝ) / (N : ℝ)))).real (Ici r))) →
          matytsinDualJ ν φ - ε / 2 ≤ discreteMatytsinJ (k := k) (1 / (N : ℝ)) Φ x₀ z := by
  intro M
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSuppν⟩ := hReg.compactSupport
  obtain ⟨C_h, hChPos, hHolder⟩ := hReg.holder
  -- Step 1: Spatial mollification `ψ := spatialMollTest φ a ha` within `ε / 8` of `matytsinDualJ ν φ`
  obtain ⟨a, ha, ha1, hMollClose⟩ := exists_spatialMoll_matytsinDualJ_close hL hReg hφ (by positivity : 0 < ε / 8)
  let ψ := spatialMollTest φ a ha
  obtain ⟨hψSupp, hψCD, hψD1, hψD2, hψDt, hψDtCD, hψDtSupp, C_moll, hCmoll0, hCmollBnd⟩ := spatialMollTest_props hφ ha
  obtain ⟨Bφ, hBφ0, hBφ⟩ := hφ.uniform_bounds
  -- Bounds on `|ψ|`, `|ψ'|`, `|ψ''|`, `|∂_t ψ|` on `[0, 1] × ℝ` by `Bφ`!
  obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props ha
  have hηInt : Integrable (symmMoll1D a ha) volume :=
    integrable_of_continuous_supp ha.le hηCD.continuous fun s hs => hηSupp s hs.le
  have hChange (F : ℝ → ℝ) (x : ℝ) : (∫ y : ℝ, symmMoll1D a ha (x - y) * F y) = ∫ u : ℝ, symmMoll1D a ha u * F (x - u) := by
    have h1 := integral_sub_left_eq_self (fun u : ℝ => symmMoll1D a ha (x - u) * F u) volume x
    convert h1.symm using 1; congr 1; funext u; rw [sub_sub_cancel]
  have hMollAbsLe {F : ℝ → ℝ} (hFC : Continuous F) (hFB : ∀ z, |F z| ≤ Bφ) (x : ℝ) :
      |∫ u : ℝ, symmMoll1D a ha u * F (x - u)| ≤ Bφ := by
    have hI : Integrable (fun u : ℝ => symmMoll1D a ha u * F (x - u)) volume :=
      (hηInt.mul_const Bφ).mono' (hηCD.continuous.mul (hFC.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηNN u)]; exact mul_le_mul_of_nonneg_left (hFB _) (hηNN u))
    calc |∫ u : ℝ, symmMoll1D a ha u * F (x - u)|
        ≤ ∫ u : ℝ, |symmMoll1D a ha u * F (x - u)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => symmMoll1D a ha u * F (x - u))
      _ ≤ ∫ u : ℝ, symmMoll1D a ha u * Bφ := integral_mono hI.abs (hηInt.mul_const Bφ) fun u => by
          rw [abs_mul, abs_of_nonneg (hηNN u)]; exact mul_le_mul_of_nonneg_left (hFB _) (hηNN u)
      _ = Bφ := by rw [integral_mul_const, hηInt1, one_mul]
  have hψBnd0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |ψ t x| ≤ Bφ := by
    dsimp only [ψ, spatialMollTest]; rw [hChange]
    exact hMollAbsLe (hφ.hCont0.comp (continuous_const.prodMk continuous_id)) (fun z => (hBφ t ht z).1) x
  have hψBnd1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |deriv (ψ t) x| ≤ Bφ := by
    rw [hψD1]; exact hMollAbsLe (hφ.hCont1.comp (continuous_const.prodMk continuous_id)) (fun z => (hBφ t ht z).2.1) x
  have hψBnd2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |deriv (deriv (ψ t)) x| ≤ Bφ := by
    rw [hψD2]; exact hMollAbsLe (hφ.hCont2.comp (continuous_const.prodMk continuous_id)) (fun z => (hBφ t ht z).2.2.1) x
  have hψBndT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |deriv (fun s => ψ s x) t| ≤ Bφ := by
    rw [(hψDt t x).deriv, hChange]
    exact hMollAbsLe (hφ.hContT.comp (continuous_const.prodMk continuous_id)) (fun z => (hBφ t ht z).2.2.2.1) x
  -- Step 2: Fix Fourier period `R_per := max R_s (hφ.R + a) + 2` and cutoff `K ≥ 1`!
  let R_per : ℝ := max R_s (hφ.R + a) + 2
  have hRper1 : 1 < R_per := by dsimp only [R_per]; linarith [le_max_left R_s (hφ.R + a)]
  have hRperPos : 0 < R_per := by linarith
  have hRsLeRper : R_s ≤ R_per := (le_max_left R_s (hφ.R + a)).trans (by dsimp only [R_per]; linarith)
  have hSuppRper (t x : ℝ) (hx : R_per - 1 < |x|) : ψ t x = 0 :=
    hψSupp t x (lt_of_le_of_lt ((le_max_right R_s (hφ.R + a)).trans (by dsimp only [R_per]; linarith)) hx)
  have hSuppD1 (t x : ℝ) (hx : R_per - 1 < |x|) : deriv (ψ t) x = 0 := deriv_eq_zero_of_supp (hSuppRper t) hx
  have hSuppD2 (t x : ℝ) (hx : R_per - 1 < |x|) : deriv (deriv (ψ t)) x = 0 := deriv_eq_zero_of_supp (hSuppD1 t) hx
  have hSuppDt (t x : ℝ) (hx : R_per - 1 < |x|) : deriv (fun s => ψ s x) t = 0 :=
    hψDtSupp t x (lt_of_le_of_lt ((le_max_right R_s (hφ.R + a)).trans (by dsimp only [R_per]; linarith)) hx)
  let C_F : ℝ := 2 * (R_per / Real.pi) ^ 2 * C_moll
  have hCF0 : 0 ≤ C_F := by dsimp only [C_F]; positivity
  let η_F : ℝ := min 1 ((ε / 8) / (6 * (M + 1) * (M + Bφ + 1)))
  have hηFPos : 0 < η_F := lt_min zero_lt_one (by positivity)
  have hηF1 : η_F ≤ 1 := min_le_left _ _
  have hηFBnd : η_F ≤ (ε / 8) / (6 * (M + 1) * (M + Bφ + 1)) := min_le_right _ _
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C_F / η_F)
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hCF_le : C_F / (K : ℝ) ≤ η_F := by
    rw [div_le_iff₀ hKPos]
    have h1 : C_F / η_F < (K : ℝ) := hK₀.trans_le (by exact_mod_cast (le_max_left K₀ 1))
    have h2 := (div_lt_iff₀ hηFPos).mp h1
    linarith only [h2]
  -- Fourier polynomials at time `t` and time-derivative Fourier polynomials
  let P (t : ℝ) : TrigPoly := fourierTrigPoly R_per hRperPos (ψ t) K
  let Pt (t : ℝ) : TrigPoly := fourierTrigPoly R_per hRperPos (fun y => deriv (fun s => ψ s y) t) K
  have hCD1 (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (ψ t)) :=
    contDiffOn_univ.mp ((hψCD t).contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hCD2 (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (ψ t))) :=
    contDiffOn_univ.mp ((hCD1 t).contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hCD3 (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv (ψ t)))) :=
    contDiffOn_univ.mp ((hCD2 t).contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hP_d1 (t : ℝ) : (P t).deriv1 = fourierTrigPoly R_per hRperPos (deriv (ψ t)) K :=
    fourierTrigPoly_deriv1 hRperPos ((hψCD t).of_le (WithTop.coe_le_coe.mpr le_top))
      (hSuppRper t (-R_per) (by rw [abs_neg, abs_of_pos hRperPos]; linarith))
      (hSuppRper t R_per (by rw [abs_of_pos hRperPos]; linarith)) K
  have hP_d2 (t : ℝ) : (P t).deriv2 = fourierTrigPoly R_per hRperPos (deriv (deriv (ψ t))) K := by
    unfold TrigPoly.deriv2; rw [hP_d1 t]
    exact fourierTrigPoly_deriv1 hRperPos
      ((hCD1 t).of_le (WithTop.coe_le_coe.mpr le_top))
      (hSuppD1 t (-R_per) (by rw [abs_neg, abs_of_pos hRperPos]; linarith))
      (hSuppD1 t R_per (by rw [abs_of_pos hRperPos]; linarith)) K
  have hP_d3 (t : ℝ) : (P t).deriv3 = fourierTrigPoly R_per hRperPos (deriv (deriv (deriv (ψ t)))) K := by
    unfold TrigPoly.deriv3; rw [hP_d2 t]
    exact fourierTrigPoly_deriv1 hRperPos ((hCD2 t).of_le (WithTop.coe_le_coe.mpr le_top))
      (hSuppD2 t (-R_per) (by rw [abs_neg, abs_of_pos hRperPos]; linarith))
      (hSuppD2 t R_per (by rw [abs_of_pos hRperPos]; linarith)) K
  -- Uniform `η_F`-closeness of `P t`, `(P t).deriv1`, `(P t).divDiff`, `Pt t` on `[-R_s, R_s]`!
  have hFClose0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-R_s) R_s) :
      |(P t).eval x - ψ t x| ≤ η_F :=
    (fourierTrigPoly_eval_sub_abs_le hRper1 hCmoll0 ((hψCD t).of_le (WithTop.coe_le_coe.mpr le_top)) (hSuppRper t)
      (fun z => (hCmollBnd t ht z).1) hK1 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hCF_le
  have hFClose1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-R_s) R_s) :
      |(P t).deriv1.eval x - deriv (ψ t) x| ≤ η_F := by
    rw [hP_d1 t]
    exact (fourierTrigPoly_eval_sub_abs_le hRper1 hCmoll0 ((hCD1 t).of_le (WithTop.coe_le_coe.mpr le_top)) (hSuppD1 t)
      (fun z => (hCmollBnd t ht z).2.1) hK1 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hCF_le
  have hFClose2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-R_s) R_s) :
      |(P t).deriv2.eval x - deriv (deriv (ψ t)) x| ≤ η_F := by
    rw [hP_d2 t]
    exact (fourierTrigPoly_eval_sub_abs_le hRper1 hCmoll0 ((hCD2 t).of_le (WithTop.coe_le_coe.mpr le_top)) (hSuppD2 t)
      (fun z => by
        have hEq4 : deriv (deriv (deriv (deriv (ψ t)))) z = iteratedDeriv 4 (ψ t) z := by
          simp [iteratedDeriv_succ, iteratedDeriv_zero]
        rw [hEq4]; exact (hCmollBnd t ht z).2.2.1) hK1 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hCF_le
  have hFCloseT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-R_s) R_s) :
      |(Pt t).eval x - deriv (fun s => ψ s x) t| ≤ η_F :=
    (fourierTrigPoly_eval_sub_abs_le hRper1 hCmoll0 ((hψDtCD t).of_le (WithTop.coe_le_coe.mpr le_top)) (hSuppDt t)
      (fun z => (hCmollBnd t ht z).2.2.2) hK1 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hCF_le
  have hFCloseDD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : ℝ) (hx : x ∈ Icc (-R_s) R_s) (hy : y ∈ Icc (-R_s) R_s) :
      |(P t).divDiff x y - divDiffSpatial ψ t x y| ≤ η_F := by
    rw [divDiffSpatial_eq_integral ((hψCD t).of_le (WithTop.coe_le_coe.mpr le_top))]
    unfold TrigPoly.divDiff
    have hEqArg : (∫ θ in (0 : ℝ)..1, (P t).deriv2.eval ((1 - θ) * x + θ * y)) =
        ∫ θ in (0 : ℝ)..1, (P t).deriv2.eval (y + θ * (x - y)) := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun θ => (P t).deriv2.eval ((1 - θ) * x + θ * y)) (1 : ℝ) (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at h1
      rw [← h1]; refine intervalIntegral.integral_congr fun θ _ => ?_; congr 1; ring
    rw [hEqArg]
    have hI1 : IntervalIntegrable (fun θ => (P t).deriv2.eval (y + θ * (x - y))) volume 0 1 :=
      ((TrigPoly.contDiff_eval _ 0).continuous.comp
        ((continuous_const (y := y)).add (continuous_id.mul (continuous_const (y := x - y))))).intervalIntegrable 0 1
    have hC2 : Continuous (fun θ : ℝ => deriv (deriv (ψ t)) (y + θ * (x - y))) :=
      (((hψCD t).continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr le_top)).comp
        ((continuous_const (y := y)).add (continuous_id.mul (continuous_const (y := x - y))))).congr
        fun θ => by simp [iteratedDeriv_succ, iteratedDeriv_zero]; rfl
    have hI2 : IntervalIntegrable (fun θ => deriv (deriv (ψ t)) (y + θ * (x - y))) volume 0 1 :=
      hC2.intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hI1 hI2]
    calc |∫ θ in (0 : ℝ)..1, _| ≤ ∫ θ in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, η_F := intervalIntegral.integral_mono_on zero_le_one (hI1.sub hI2).abs intervalIntegrable_const
          fun θ hθ => hFClose2 t ht (y + θ * (x - y)) ⟨by nlinarith [hx.1, hy.1, hθ.1, hθ.2], by nlinarith [hx.2, hy.2, hθ.1, hθ.2]⟩
      _ = η_F := by simp
  -- Uniform `norm0` bounds on `P t`, `(P t).deriv1`, `(P t).deriv2`, `(P t).deriv3`, `Pt t`, `(Pt t).deriv1` for `t ∈ [0, 1]`!
  let B_K : ℝ := 2 * (2 * (K : ℝ) + 1) * (max Bφ C_moll + 1)
  have hBKPos : 0 < B_K := by dsimp only [B_K]; positivity
  have hNormP0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (P t).norm0 ≤ B_K :=
    (fourierTrigPoly_norm0_le hRperPos hBφ0 (hψCD t).continuous (hψBnd0 t ht) K).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_max_left Bφ C_moll]) (by positivity))
  have hNormP1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (P t).deriv1.norm0 ≤ B_K := by
    rw [hP_d1 t]
    exact (fourierTrigPoly_norm0_le hRperPos hBφ0 (hCD1 t).continuous (hψBnd1 t ht) K).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_max_left Bφ C_moll]) (by positivity))
  have hNormP2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (P t).deriv2.norm0 ≤ B_K := by
    rw [hP_d2 t]
    exact (fourierTrigPoly_norm0_le hRperPos hBφ0 (hCD2 t).continuous (hψBnd2 t ht) K).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_max_left Bφ C_moll]) (by positivity))
  have hNormP3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (P t).deriv3.norm0 ≤ B_K := by
    rw [hP_d3 t]
    exact (fourierTrigPoly_norm0_le hRperPos hCmoll0 (hCD3 t).continuous (fun x => (hCmollBnd t ht x).2.1) K).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_max_right Bφ C_moll]) (by positivity))
  have hNormPt0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (Pt t).norm0 ≤ B_K :=
    (fourierTrigPoly_norm0_le hRperPos hBφ0 (hψDtCD t).continuous (hψBndT t ht) K).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_max_left Bφ C_moll]) (by positivity))
  let ω_max : ℝ := 2 * Real.pi * (K : ℝ) / (2 * R_per)
  have hωmax0 : 0 ≤ ω_max := by dsimp only [ω_max]; positivity
  have hNormPt1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (Pt t).deriv1.norm0 ≤ ω_max * B_K := by
    have hLe : ∀ (L_tp : TrigPoly), (∀ tr ∈ L_tp, |tr.1| ≤ ω_max) → L_tp.deriv1.norm0 ≤ ω_max * L_tp.norm0 := by
      intro L_tp
      induction L_tp with
      | nil => intro _; simp [TrigPoly.deriv1, TrigPoly.norm0]
      | cons tr tl ih =>
        intro htr
        simp only [TrigPoly.deriv1, TrigPoly.norm0, List.map_cons, List.sum_cons, abs_neg, abs_mul]
        have hHead : |tr.1| * |tr.2.2| + |tr.1| * |tr.2.1| ≤ ω_max * (|tr.2.1| + |tr.2.2|) := by
          have h1 := htr tr List.mem_cons_self
          nlinarith [abs_nonneg tr.2.1, abs_nonneg tr.2.2]
        have hTail := ih (fun x hx => htr x (List.mem_cons_of_mem _ hx))
        dsimp only [TrigPoly.deriv1, TrigPoly.norm0] at hTail
        linarith only [hHead, hTail]
    refine (hLe (Pt t) fun tr htr => ?_).trans (mul_le_mul_of_nonneg_left (hNormPt0 t ht) hωmax0)
    dsimp only [Pt, fourierTrigPoly] at htr
    rw [List.mem_map] at htr
    obtain ⟨j, hj, rfl⟩ := htr
    rw [List.mem_range] at hj
    dsimp only
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * R_per)]
    have hAbsJ : |(((j : ℤ) - (K : ℤ) : ℤ) : ℝ)| ≤ (K : ℝ) := by
      have h1 : -(K : ℝ) ≤ (((j : ℤ) - (K : ℤ) : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      have h2 : (((j : ℤ) - (K : ℤ) : ℤ) : ℝ) ≤ (K : ℝ) := by
        have : j ≤ 2 * K := by omega
        have hR : (j : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast this
        push_cast; linarith
      exact abs_le.mpr ⟨h1, h2⟩
    dsimp only [ω_max]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAbsJ (by positivity)) (by positivity)
  let J_F := trigPolyMatytsinJ ν P Pt
  -- Joint continuity of the spatial derivatives of `ψ` and its time derivative.
  have hψCont1 : Continuous (Function.uncurry fun t => deriv (ψ t)) := by
    have hEq : Function.uncurry (fun t => deriv (ψ t)) = fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * deriv (φ p.1) (p.2 - u) :=
      funext fun ⟨t, x⟩ => hψD1 t x
    rw [hEq]
    exact continuous_spatialMoll_conv (F := fun t x => deriv (φ t) x) ha hφ.hCont1 hφ.deriv_supp.1
  have hψCont2 : Continuous (Function.uncurry fun t => deriv (deriv (ψ t))) := by
    have hEq : Function.uncurry (fun t => deriv (deriv (ψ t))) = fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * deriv (deriv (φ p.1)) (p.2 - u) :=
      funext fun ⟨t, x⟩ => hψD2 t x
    rw [hEq]
    exact continuous_spatialMoll_conv (F := fun t x => deriv (deriv (φ t)) x)
      ha hφ.hCont2 hφ.deriv_supp.2.1
  have hψContT : Continuous (Function.uncurry fun t x => deriv (fun s => ψ s x) t) := by
    have hEq : Function.uncurry (fun t x => deriv (fun s => ψ s x) t) = fun p : ℝ × ℝ => ∫ u : ℝ, symmMoll1D a ha u * deriv (fun s => φ s (p.2 - u)) p.1 :=
      funext fun ⟨t, x⟩ => by change deriv (fun s => ψ s x) t = _; rw [(hψDt t x).deriv, hChange]
    rw [hEq]
    exact continuous_spatialMoll_conv (F := fun t x => deriv (fun s => φ s x) t)
      ha hφ.hContT hφ.deriv_supp.2.2.1
  have hPCont1 : Continuous (fun p : ℝ × ℝ => (P p.1).deriv1.eval p.2) := by
    have hEq : (fun p : ℝ × ℝ => (P p.1).deriv1.eval p.2) = fun p => (fourierTrigPoly R_per hRperPos (deriv (ψ p.1)) K).eval p.2 :=
      funext fun p => by rw [hP_d1]
    exact (continuous_fourierTrigPoly_eval hRperPos K (F := fun t x => deriv (ψ t) x) hψCont1).congr
      (fun p => congrFun hEq.symm p)
  have hPCont2 : Continuous (fun p : ℝ × ℝ => (P p.1).deriv2.eval p.2) := by
    have hEq : (fun p : ℝ × ℝ => (P p.1).deriv2.eval p.2) = fun p => (fourierTrigPoly R_per hRperPos (deriv (deriv (ψ p.1))) K).eval p.2 :=
      funext fun p => by rw [hP_d2]
    exact (continuous_fourierTrigPoly_eval hRperPos K (F := fun t x => deriv (deriv (ψ t)) x) hψCont2).congr
      (fun p => congrFun hEq.symm p)
  have hPtCont : Continuous (fun p : ℝ × ℝ => (Pt p.1).eval p.2) :=
    continuous_fourierTrigPoly_eval hRperPos K (F := fun t x => deriv (fun s => ψ s x) t) hψContT
  have hPContDD : Continuous (fun p : ℝ × (ℝ × ℝ) => (P p.1).divDiff p.2.1 p.2.2) :=
    continuous_trigPoly_divDiff hPCont2
  have hJFClose : |J_F - matytsinDualJ ν ψ| ≤ ε / 8 :=
    trigPolyMatytsinJ_sub_abs_le hL hReg (M := M) rfl hM0 hBφ0 hηFPos hηF1 hε hηFBnd hSuppν
      (ψ := ψ) (P := P) (Pt := Pt) hψCD hψDtCD hψCont1 hψCont2 hψContT hPCont1 hPtCont hPContDD
      hψBnd1 hFClose0 hFClose1 hFCloseT hFCloseDD
  -- Step 3: Choose time mesh `N ≥ 2` for fixed `K`!
  let C_err : ℝ := (2 / 3 : ℝ) * (((1 / 2 : ℝ) * M * B_K + B_K * B_K) * (6 + 6 * B_K) * M ^ (3 / 2 : ℝ))
  have hCerr0 : 0 ≤ C_err := by dsimp only [C_err]; positivity
  -- Uniform continuity of `g_DD` and `g_Sq` on `[0, 1]`
  let g_DD (t : ℝ) : ℝ := ∫ x, ∫ y, (P t).divDiff x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)
  let g_Sq (t : ℝ) : ℝ := ∫ x, ((P t).deriv1.eval x) ^ 2 ∂ν (clampUnitTime t)
  have hgDD_cont : Continuous g_DD :=
    continuous_double_integral_of_regularLimit hL hReg (F := fun t x y => (P t).divDiff x y) hPContDD
  have hgSq_cont : Continuous g_Sq :=
    continuous_integral_of_regularLimit hL hReg (F := fun t x => ((P t).deriv1.eval x) ^ 2)
      (continuous_uncurry_sq (F := fun t x => (P t).deriv1.eval x) hPCont1)
  obtain ⟨δ_DD, hδDD, hUCDD⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hgDD_cont.continuousOn (s := Icc 0 1)) (ε / 24) (by positivity)
  obtain ⟨δ_Sq, hδSq, hUCSq⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hgSq_cont.continuousOn (s := Icc 0 1)) (ε / 24) (by positivity)
  -- Time-Holder error constant for the `Pt` telescoping integral
  let C_tK : ℝ := (6 * B_K + 2 * (ω_max * B_K) * (M + 2 * (R_s + C_h + 1))) * C_h
  -- Pick `N ≥ 2` beating all 4 bounds simultaneously!
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((4 * C_err / ε) ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ_DD)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / δ_Sq)
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt ((24 * C_tK / ε) ^ 3)
  let N : ℕ := max (max (max N₁ N₂) (max N₃ N₄)) 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNRPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Φ_full (r : ℕ) : TrigPoly := P ((r : ℝ) / (N : ℝ))
  let Φ (m : Fin N) : TrigPoly := Φ_full m.val
  have hStepErr : (∑ m : Fin N, dysonOneStepErr M (1 / (N : ℝ)) (Φ m)) ≤ ε / 4 := by
    have hEach (m : Fin N) : dysonOneStepErr M (1 / (N : ℝ)) (Φ m) ≤ C_err * (1 / (N : ℝ)) ^ (3 / 2 : ℝ) := by
      have hm01 : (m.val : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast m.isLt.le)⟩
      unfold dysonOneStepErr; dsimp only [C_err, Φ, Φ_full]
      have h1 := hNormP1 _ hm01; have h2 := hNormP2 _ hm01; have h3 := hNormP3 _ hm01
      have hR1 : 6 + 6 * (P ((m.val : ℝ) / (N : ℝ))).deriv1.norm0 ≤ 6 + 6 * B_K := by linarith
      have hL1 : (1 / 2 : ℝ) * M * (P ((m.val : ℝ) / (N : ℝ))).deriv3.norm0 +
          (P ((m.val : ℝ) / (N : ℝ))).deriv1.norm0 * (P ((m.val : ℝ) / (N : ℝ))).deriv2.norm0 ≤
          (1 / 2 : ℝ) * M * B_K + B_K * B_K :=
        add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
          (mul_le_mul h1 h2 (TrigPoly.norm0_nonneg _) hBKPos.le)
      have hProd := mul_le_mul hL1 hR1 (by have := (P ((m.val : ℝ) / (N : ℝ))).deriv1.norm0_nonneg; positivity) (by positivity)
      have hM32 : 0 ≤ M ^ (3 / 2 : ℝ) := Real.rpow_nonneg hM0.le _
      have hPow : 0 ≤ (1 / (N : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hProd hM32) (by norm_num)) hPow
    calc ∑ m : Fin N, dysonOneStepErr M (1 / (N : ℝ)) (Φ m)
        ≤ ∑ _ : Fin N, (C_err * (1 / (N : ℝ)) ^ (3 / 2 : ℝ)) := Finset.sum_le_sum fun m _ => hEach m
      _ = C_err / Real.sqrt (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hPowEq : (N : ℝ) * (1 / (N : ℝ)) ^ (3 / 2 : ℝ) = 1 / Real.sqrt (N : ℝ) := by
            rw [one_div, Real.inv_rpow hNRPos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
              Real.rpow_add hNRPos, Real.rpow_one, ← Real.sqrt_eq_rpow]
            field_simp [hNRPos.ne', (Real.sqrt_pos.mpr hNRPos).ne']
          rw [← mul_assoc, mul_comm (N : ℝ) C_err, mul_assoc, hPowEq]; ring
      _ ≤ ε / 4 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hNRPos)]
          have hN1Lt : (4 * C_err / ε) ^ 2 < (N : ℝ) :=
            hN₁.trans_le (by exact_mod_cast (((le_max_left N₁ N₂).trans (le_max_left _ _)).trans (le_max_left _ _)))
          have hSqLt : 4 * C_err / ε < Real.sqrt (N : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C_err / ε)]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hN1Lt
          have hMul := mul_lt_mul_of_pos_left hSqLt (by positivity : 0 < ε / 4)
          have hEq : ε / 4 * (4 * C_err / ε) = C_err := by field_simp [hε.ne']
          linarith only [hMul, hEq]
  -- Discrete continuum functional `J_disc_ν` evaluated on `ν` at mesh `N`, within `ε / 8` of `J_F`!
  let νAt (r : ℕ) : Measure ℝ := ν (clampUnitTime ((r : ℝ) / (N : ℝ)))
  let J_disc_ν : ℝ :=
    (∫ x, (Φ_full N).eval x ∂νAt N) - (∫ x, (Φ_full 0).eval x ∂νAt 0) -
    (∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1)) -
    (1 / 2 : ℝ) * (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂νAt m.val ∂νAt m.val) -
    (1 / 2 : ℝ) * (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂νAt m.val)
  have hDiscClose : |J_disc_ν - J_F| ≤ ε / 8 := by
    have hNδDD : 1 / δ_DD < (N : ℝ) := hN₂.trans_le (by
      exact_mod_cast (((le_max_right N₁ N₂).trans (le_max_left _ _)).trans (le_max_left _ _)))
    have hNδSq : 1 / δ_Sq < (N : ℝ) := hN₃.trans_le (by
      exact_mod_cast (((le_max_left N₃ N₄).trans (le_max_right _ _)).trans (le_max_left _ _)))
    have hN4Lt : (24 * C_tK / ε) ^ 3 < (N : ℝ) := hN₄.trans_le (by
      exact_mod_cast (((le_max_right N₃ N₄).trans (le_max_right _ _)).trans (le_max_left _ _)))
    have hTemporalFTC (t₁ t₂ : ℝ) (ht : t₁ ≤ t₂) (x : ℝ) :
        (P t₂).eval x - (P t₁).eval x = ∫ s in t₁..t₂, (Pt s).eval x :=
      fourierTrigPoly_spatialMoll_time_sub hφ ha hRperPos K ht x
    exact trigPolyDiscreteMatytsinJ_sub_abs_le hL hReg hRsPos hChPos hBKPos hωmax0
      hε hδDD hδSq hSuppν hHolder hN2 hNRPos hNδDD hNδSq hN4Lt
      (P := P) (Pt := Pt) hPtCont hTemporalFTC hNormPt0 hNormPt1 hgDD_cont hgSq_cont hUCDD hUCSq
  -- Step 4: Now `K` and `N` are FIXED — choose spatial tolerance `η > 0` so `|discreteMatytsinJ - J_disc_ν| ≤ ε / 8`!
  let R_c0 : ℝ := R_s + 2
  let C_sp1 : ℝ := 6 * B_K + 2 * B_K * (M + 2 * R_c0)
  let C_spDiff : ℝ := 6 * (2 * B_K) + 2 * (2 * B_K) * (M + 2 * R_c0)
  let C_spDD : ℝ := 2 * M * (6 * B_K + 2 * B_K * (M + 2 * R_c0))
  let C_spSq : ℝ := 6 * B_K ^ 2 + 2 * (2 * B_K ^ 2) * (M + 2 * R_c0)
  let C_spTot : ℝ := 2 * C_sp1 + (N : ℝ) * C_spDiff + (1 / 2 : ℝ) * C_spDD + (1 / 2 : ℝ) * C_spSq + 1
  have hCspPos : 0 < C_spTot := by dsimp only [C_spTot, C_sp1, C_spDiff, C_spDD, C_spSq, R_c0]; positivity
  let η : ℝ := min (1 / 5) ((ε / 8) / (5 * C_spTot))
  have hηPos : 0 < η := lt_min (by norm_num) (by positivity)
  have h5η1 : 5 * η ≤ 1 := by have := min_le_left (1 / 5 : ℝ) ((ε / 8) / (5 * C_spTot)); linarith
  have h5ηBnd : C_spTot * (5 * η) ≤ ε / 8 := by
    have h1 : η ≤ (ε / 8) / (5 * C_spTot) := min_le_right _ _
    calc C_spTot * (5 * η) ≤ C_spTot * (5 * ((ε / 8) / (5 * C_spTot))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hCspPos.le
      _ = ε / 8 := by field_simp [hCspPos.ne']
  refine ⟨N, hN2, Φ, η, hηPos, hStepErr, ?_⟩
  intro k n hk hRatio x₀ z hApp0 hAppZ
  -- Express `discreteMatytsinJ` via empirical measures `μ r` and compare term-by-term with `J_disc_ν`!
  rw [discreteMatytsinJ_eq_empirical_sum hk (by omega : 1 ≤ N) Φ_full x₀ z]
  let xAt (r : ℕ) : Fin n → ℝ := if h0 : r = 0 then x₀ else if hN' : r - 1 < N then z ⟨r - 1, hN'⟩ else x₀
  let μ (r : ℕ) : Measure ℝ := tallEmpiricalMeasure k (fun i => xAt r i / Real.sqrt (k : ℝ))
  have hμTot (r : ℕ) : μ r univ = ENNReal.ofReal M := by
    dsimp only [μ]; rw [tallEmpiricalMeasure_univ hk]
    have hDiv : (n : ℝ) / (k : ℝ) = M := (div_eq_iff (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)).mpr hRatio
    rw [hDiv]
  have hAppAll (r : ℕ) (hr : r ≤ N) : TallTailApprox (5 * η) (fun u => (μ r).real (Ici u)) (fun u => (νAt r).real (Ici u)) := by
    have hTailEq : (fun u => (μ r).real (Ici u)) = tallEmpiricalTail k (fun i => xAt r i / Real.sqrt (k : ℝ)) :=
      funext fun u => tallEmpiricalMeasure_tail k _ u
    rw [hTailEq]
    by_cases hr0 : r = 0
    · subst hr0
      have hx0 : xAt 0 = x₀ := rfl
      have hν0' : νAt 0 = ν unitTimeZero := by dsimp only [νAt]; simp [clampUnitTime_of_le_zero le_rfl]
      rw [hx0, hν0']; exact hApp0
    · have hLt : r - 1 < N := by omega
      have hxr : xAt r = z ⟨r - 1, hLt⟩ := by dsimp only [xAt]; rw [dif_neg hr0, dif_pos hLt]
      have hEqR : (⟨r - 1, hLt⟩ : Fin N).val + 1 = r := by dsimp only; omega
      rw [hxr]; simpa only [hEqR] using hAppZ ⟨r - 1, hLt⟩
  have hR_cLe : R_s + 5 * η + 1 ≤ R_c0 := by dsimp only [R_c0]; linarith
  have hPolyClose (r : ℕ) (hr : r ≤ N) (s : ℕ) (hs : s ≤ N) :
      |(∫ x, (Φ_full s).eval x ∂μ r) - (∫ x, (Φ_full s).eval x ∂νAt r)| ≤ C_sp1 * (5 * η) := by
    have hs01 : (s : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast hs)⟩
    have hEst := abs_integral_sub_le_of_tallTailApprox hM0 hRsPos (by positivity : 0 ≤ 5 * η) hBKPos.le hBKPos.le
      (hμTot r) (hReg.total _) (hSuppν _) (hAppAll r hr)
      (fun x => TrigPoly.hasDerivAt_eval (Φ_full s) x) (TrigPoly.contDiff_eval (Φ_full s).deriv1 0).continuous
      (fun x => ((Φ_full s).abs_eval_le x).trans (hNormP0 _ hs01))
      (fun x => ((Φ_full s).deriv1.abs_eval_le x).trans (hNormP1 _ hs01))
    refine hEst.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp only [C_sp1]; nlinarith [hBKPos, hR_cLe]
  have hDiffClose (m : Fin N) :
      |(∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂μ (m.val + 1)) -
       (∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1))| ≤ C_spDiff * (5 * η) := by
    have h1 : (m.val : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast m.isLt.le)⟩
    have h2 : ((m.val + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast m.isLt)⟩
    have hEst := abs_integral_sub_le_of_tallTailApprox hM0 hRsPos (by positivity : 0 ≤ 5 * η) (by positivity : 0 ≤ 2 * B_K)
      (by positivity : 0 ≤ 2 * B_K) (hμTot (m.val + 1)) (hReg.total _) (hSuppν _) (hAppAll (m.val + 1) m.isLt)
      (f := fun x => (Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x)
      (f' := fun x => (Φ_full (m.val + 1)).deriv1.eval x - (Φ_full m.val).deriv1.eval x)
      (fun x => (TrigPoly.hasDerivAt_eval _ x).sub (TrigPoly.hasDerivAt_eval _ x))
      ((TrigPoly.contDiff_eval _ 0).continuous.sub (TrigPoly.contDiff_eval _ 0).continuous)
      (fun x => (abs_sub _ _).trans (by linarith [(Φ_full (m.val + 1)).abs_eval_le x, (Φ_full m.val).abs_eval_le x, hNormP0 _ h2, hNormP0 _ h1]))
      (fun x => (abs_sub _ _).trans (by linarith [(Φ_full (m.val + 1)).deriv1.abs_eval_le x, (Φ_full m.val).deriv1.abs_eval_le x, hNormP1 _ h2, hNormP1 _ h1]))
    refine hEst.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp only [C_spDiff]; nlinarith [hBKPos, hR_cLe]
  have hDDClose (m : Fin N) :
      |(∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂μ m.val ∂μ m.val) -
       (∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂νAt m.val ∂νAt m.val)| ≤ C_spDD * (5 * η) := by
    have h1 : (m.val : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast m.isLt.le)⟩
    have hEst := abs_trigPoly_divDiff_doubleIntegral_sub_le hM0 hRsPos (by positivity : 0 ≤ 5 * η)
      (hμTot m.val) (hReg.total _) (hSuppν _) (hAppAll m.val m.isLt.le) (Φ_full m.val)
    refine hEst.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp only [C_spDD]
    have h2 := hNormP2 _ h1; have h3 := hNormP3 _ h1
    have hInner : 6 * (Φ_full m.val).deriv2.norm0 + 2 * (Φ_full m.val).deriv3.norm0 * (M + 2 * (R_s + 5 * η + 1)) ≤
        6 * B_K + 2 * B_K * (M + 2 * R_c0) := by
      have hA : (Φ_full m.val).deriv3.norm0 * (M + 2 * (R_s + 5 * η + 1)) ≤ B_K * (M + 2 * R_c0) :=
        mul_le_mul h3 (by linarith) (by positivity) hBKPos.le
      linarith only [h2, hA]
    exact mul_le_mul_of_nonneg_left hInner (by positivity)
  have hSqClose (m : Fin N) :
      |(∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂μ m.val) -
       (∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂νAt m.val)| ≤ C_spSq * (5 * η) := by
    have h1 : (m.val : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast m.isLt.le)⟩
    have hEst := abs_integral_sub_le_of_tallTailApprox hM0 hRsPos (by positivity : 0 ≤ 5 * η) (sq_nonneg B_K)
      (by positivity : 0 ≤ 2 * B_K ^ 2) (hμTot m.val) (hReg.total _) (hSuppν _) (hAppAll m.val m.isLt.le)
      (f := fun x => ((Φ_full m.val).deriv1.eval x) ^ 2)
      (f' := fun x => 2 * (Φ_full m.val).deriv1.eval x * (Φ_full m.val).deriv2.eval x)
      (fun x => by
        convert (TrigPoly.hasDerivAt_eval (Φ_full m.val).deriv1 x).pow 2 using 1
        dsimp only [TrigPoly.deriv2]; ring)
      ((continuous_const.mul (TrigPoly.contDiff_eval _ 0).continuous).mul (TrigPoly.contDiff_eval _ 0).continuous)
      (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (((Φ_full m.val).deriv1.abs_eval_le x).trans (hNormP1 _ h1)) 2)
      (fun x => by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), sq]
        have hP := mul_le_mul (((Φ_full m.val).deriv1.abs_eval_le x).trans (hNormP1 _ h1))
          (((Φ_full m.val).deriv2.abs_eval_le x).trans (hNormP2 _ h1)) (abs_nonneg _) hBKPos.le
        linarith only [hP])
    refine hEst.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp only [C_spSq]; nlinarith [sq_nonneg B_K, hR_cLe]
  -- Combine all 5 spatial comparison errors (`≤ C_spTot * (5 * η) ≤ ε / 8`)!
  have hSpErr :
      |((∫ x, (Φ_full N).eval x ∂μ N) - (∫ x, (Φ_full 0).eval x ∂μ 0) -
        (∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂μ (m.val + 1)) -
        (1 / 2 : ℝ) * (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂μ m.val ∂μ m.val) -
        (1 / 2 : ℝ) * (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂μ m.val)) -
       J_disc_ν| ≤ ε / 8 := by
    have hE_N := hPolyClose N le_rfl N le_rfl
    have hE_0 := hPolyClose 0 (Nat.zero_le N) 0 (Nat.zero_le N)
    have hE_D : |(∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂μ (m.val + 1)) -
        (∑ m : Fin N, ∫ x, ((Φ_full (m.val + 1)).eval x - (Φ_full m.val).eval x) ∂νAt (m.val + 1))| ≤
        (N : ℝ) * C_spDiff * (5 * η) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ m : Fin N, _| ≤ ∑ m : Fin N, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, (C_spDiff * (5 * η)) := Finset.sum_le_sum fun m _ => hDiffClose m
        _ = (N : ℝ) * C_spDiff * (5 * η) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hE_DD : |(1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂μ m.val ∂μ m.val) -
        (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ∫ y, (Φ_full m.val).divDiff x y ∂νAt m.val ∂νAt m.val)| ≤
        C_spDD * (5 * η) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
      calc (1 / (N : ℝ)) * |∑ m : Fin N, _| ≤ (1 / (N : ℝ)) * ∑ m : Fin N, |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (N : ℝ)) * ∑ _ : Fin N, (C_spDD * (5 * η)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hDDClose m) (by positivity)
        _ = C_spDD * (5 * η) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNRPos.ne']
    have hE_Sq : |(1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂μ m.val) -
        (1 / (N : ℝ)) * (∑ m : Fin N, ∫ x, ((Φ_full m.val).deriv1.eval x) ^ 2 ∂νAt m.val)| ≤
        C_spSq * (5 * η) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
      calc (1 / (N : ℝ)) * |∑ m : Fin N, _| ≤ (1 / (N : ℝ)) * ∑ m : Fin N, |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (N : ℝ)) * ∑ _ : Fin N, (C_spSq * (5 * η)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hSqClose m) (by positivity)
        _ = C_spSq * (5 * η) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNRPos.ne']
    have hTri : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ, |x₁ - x₂ - x₃ - (1 / 2) * x₄ - (1 / 2) * x₅| ≤
        |x₁| + |x₂| + |x₃| + (1 / 2) * |x₄| + (1 / 2) * |x₅| := fun x₁ x₂ x₃ x₄ x₅ => by
      have h1 := abs_sub (x₁ - x₂ - x₃ - (1 / 2) * x₄) ((1 / 2) * x₅)
      have h2 := abs_sub (x₁ - x₂ - x₃) ((1 / 2) * x₄)
      have h3 := abs_sub (x₁ - x₂) x₃
      have h4 := abs_sub x₁ x₂
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
      linarith only [h1, h2, h3, h4]
    dsimp only [J_disc_ν]
    have hSub5 : ∀ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ,
        (a₁ - a₂ - a₃ - (1 / 2) * a₄ - (1 / 2) * a₅) -
        (b₁ - b₂ - b₃ - (1 / 2) * b₄ - (1 / 2) * b₅) =
        (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃) - (1 / 2) * (a₄ - b₄) - (1 / 2) * (a₅ - b₅) :=
      fun _ _ _ _ _ _ _ _ _ _ => by ring
    have hAssoc : ∀ x y z : ℝ, (1 / 2 : ℝ) * x * y = (1 / 2 : ℝ) * (x * y) := fun _ _ _ => by ring
    simp only [mul_assoc]
    rw [hSub5]
    have hNN : 0 ≤ 5 * η := by positivity
    exact (hTri _ _ _ _ _).trans (by dsimp only [C_spTot] at h5ηBnd; linarith only [hE_N, hE_0, hE_D, hE_DD, hE_Sq, h5ηBnd, hNN])
  -- Chain the 4 `ε / 8` estimates!
  have hA1 := (abs_le.mp hMollClose).1
  have hA2 := (abs_le.mp hJFClose).1
  have hA3 := (abs_le.mp hDiscClose).1
  have hA4 := (abs_le.mp hSpErr).1
  linarith only [hA1, hA2, hA3, hA4]


/-! ### Part 3B: Disintegration LDP Comparison (`matytsinDualJ_le_dysonFlowAction`) -/

/-- Enlarging the support radius parameter of a `SmoothHydroFlow` leaves `ρ`, `u`, and
`dysonFlowAction` completely unchanged. -/
def SmoothHydroFlow.enlargeRadius {M R₁ R₂ : ℝ} (flow : SmoothHydroFlow M R₁)
    (hR : R₁ ≤ R₂) : SmoothHydroFlow M R₂ where
  ρ := flow.ρ
  u := flow.u
  hM := flow.hM
  hR₀ := flow.hR₀.trans hR
  hρ_smooth := flow.hρ_smooth
  hu_smooth := flow.hu_smooth
  hρ_nonneg := flow.hρ_nonneg
  hρ_supp := fun t x hx => flow.hρ_supp t x (hR.trans_lt hx)
  hu_supp := fun t x hx => flow.hu_supp t x (hR.trans_lt hx)
  hρ_mass := flow.hρ_mass
  hContEq := flow.hContEq

private theorem tallEmpiricalTail_antitone (k : ℕ) {n : ℕ} (v : Fin n → ℝ) :
    Antitone (tallEmpiricalTail k v) := by
  intro a b hab
  unfold tallEmpiricalTail
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
  exact_mod_cast Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hab.trans hi

private theorem tallTailApprox_refl_of_antitone {T : ℝ → ℝ} (hT : Antitone T)
    {η : ℝ} (hη : 0 ≤ η) : TallTailApprox η T T := fun z =>
  ⟨(sub_le_self _ hη).trans (hT (by linarith)), (hT (by linarith)).trans (le_add_of_nonneg_right hη)⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem 3B (Disintegration LDP Comparison)**:
For any regular subsequential limit `ν` of `freeOrderedBridgeMeasure` along `kSeq`, any
`SmoothCompactTest φ`, any `ε > 0`, and any radius `R₀ ≥ U * L + U + 1`, there exists an
endpoint Lévy tolerance `δ_end > 0` (independent of `flow`) such that for EVERY
`flow : SmoothHydroFlow (L^(3/2)) R₀` matching `ν` within `δ_end` at `t = 0, 1`:
`matytsinDualJ ν φ ≤ dysonFlowAction flow + ε`. -/
theorem matytsinDualJ_le_dysonFlowAction {L U R₀ : ℝ} {G H : ℝ → ℝ}
    {kSeq : ℕ → ℕ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H)
    (hkMono : StrictMono kSeq)
    (hkExact : ∀ j : ℕ, ∃ n : ℕ, kSeq j ≤ n ∧ (n : ℝ) = L ^ (3 / 2 : ℝ) * (kSeq j : ℝ))
    (hReg : TallBridgeRegularLimit L G H ν)
    (hSubConv : TallSubseqConverges L G H kSeq ν)
    {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ)
    {ε : ℝ} (hε : 0 < ε)
    (hR₀ : U * L + U + 1 ≤ R₀) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    ∃ δ_end > (0 : ℝ),
      ∀ (flow : SmoothHydroFlow M R₀),
        TallTailApprox δ_end (fun z => ∫ x in Ici z, flow.ρ 0 x)
          (fun z => (ν unitTimeZero).real (Ici z)) →
        TallTailApprox δ_end (fun z => ∫ x in Ici z, flow.ρ 1 x)
          (fun z => (ν unitTimeOne).real (Ici z)) →
        matytsinDualJ ν φ ≤ dysonFlowAction flow + ε := by
  intro M
  have hM1 : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hR₀Pos : 0 < R₀ := by
    have hUL : 0 ≤ U * L := mul_nonneg hU (by linarith)
    linarith
  obtain ⟨N, hN2, Φ, η, hηPos, hStepErr, hDiscLower⟩ :=
    exists_discreteMatytsinJ_lower_of_approx hL hReg hφ (by positivity : 0 < ε / 2)
  let δ₀ : ℝ := (η / 4) ^ 2 / (4 * (M + R₀ + 1))
  have hδ₀Pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  let δ_end : ℝ := min (δ₀ / 2) η
  have hδendPos : 0 < δ_end := lt_min (half_pos hδ₀Pos) hηPos
  refine ⟨δ_end, hδendPos, fun flow hEnd0 hEnd1 => ?_⟩
  let C_tail : ℝ := ∑ m : Fin N, dysonOneStepTailErr M (1 / (N : ℝ)) (Φ m)
  obtain ⟨K_ldp, hLdp⟩ := dysonMotion_ldp_lower flow hηPos (by positivity : 0 < ε / 4)
  -- Pick a single large index `j` where all asymptotic conditions hold simultaneously!
  have hkAtTop : Tendsto kSeq atTop atTop := hkMono.tendsto_atTop
  have hEvG := hkAtTop.eventually (eventually_tallRankReferenceSample_tailApprox hM0 hδendPos hG.2.1 hG.1)
  have hEvH := hkAtTop.eventually (eventually_tallRankReferenceSample_tailApprox hM0 hηPos hH.2.1 hH.1)
  have hEvSub := hSubConv η hηPos (1 / 4) (by norm_num)
  obtain ⟨K_tail, hKtail⟩ := exists_nat_gt (Real.sqrt (max ((C_tail + Real.log 4 + 1) / (ε / 4)) 0))
  let K_min : ℕ := max (max K_ldp K_tail) (max (Nat.ceil M + 1) 1)
  have hEvK : ∀ᶠ j in atTop, K_min ≤ kSeq j := hkAtTop.eventually (eventually_ge_atTop K_min)
  obtain ⟨j, hkMin, ⟨hkPos, hRefG⟩, ⟨_, hRefH⟩, hSubJ⟩ :=
    (hEvK.and (hEvG.and (hEvH.and hEvSub))).exists
  let k : ℕ := kSeq j
  obtain ⟨n, hkn, hRatio⟩ := hkExact j
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
  have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkR.ne').mpr hRatio
  have hS_eq : tallBridgeHeightScale k = Real.sqrt (k : ℝ) := tallBridgeHeightScale_eq_sqrt hkPos
  have hS_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hnPos : 0 < n := hkPos.trans_le hkn
  obtain ⟨m₀, rfl⟩ : ∃ m₀ : ℕ, n = m₀ + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hRefGStrict, hRefGTail⟩ := hRefG (m₀ + 1) hMass
  obtain ⟨hRefHStrict, hRefHTail⟩ := hRefH (m₀ + 1) hMass
  obtain ⟨E, hEMeas, hEPr, hEGood⟩ := hSubJ (m₀ + 1) hkn hRatio
  -- Descending and ascending endpoint arrays
  let a_k : Fin (m₀ + 1) → ℝ := tallFixedBridgeEndpoint G k (m₀ + 1)
  let b_k : Fin (m₀ + 1) → ℝ := tallFixedBridgeEndpoint H k (m₀ + 1)
  have haStrict : StrictAnti a_k := fun _ _ hij =>
    mul_lt_mul_of_pos_left (hRefGStrict hij) (tallBridgeHeightScale_pos hkPos)
  have hbStrict : StrictAnti b_k := fun _ _ hij =>
    mul_lt_mul_of_pos_left (hRefHStrict hij) (tallBridgeHeightScale_pos hkPos)
  let x₀_vec : Fin (m₀ + 1) → ℝ := a_k ∘ Fin.rev
  have hx₀Strict : StrictMono x₀_vec := fun _ _ hij => haStrict (Fin.rev_lt_rev.mpr hij)
  let x₀ : closedChamber (m₀ + 1) := ⟨x₀_vec, hx₀Strict.monotone⟩
  have haNorm (i : Fin (m₀ + 1)) : a_k i / Real.sqrt (k : ℝ) = tallRankReferenceSample G k (m₀ + 1) i := by
    rw [← hS_eq]; exact congrFun (tallFixedBridgeEndpoint_normalized hkPos) i
  have hbNorm (i : Fin (m₀ + 1)) : b_k i / Real.sqrt (k : ℝ) = tallRankReferenceSample H k (m₀ + 1) i := by
    rw [← hS_eq]; exact congrFun (tallFixedBridgeEndpoint_normalized hkPos) i
  have hx₀TailEq : tallEmpiricalTail k (fun i => x₀.val i / Real.sqrt (k : ℝ)) =
      tallEmpiricalTail k (tallRankReferenceSample G k (m₀ + 1)) := by
    funext z
    calc tallEmpiricalTail k (fun i => x₀.val i / Real.sqrt (k : ℝ)) z
        = tallEmpiricalTail k (fun i => a_k i.rev / Real.sqrt (k : ℝ)) z := rfl
      _ = tallEmpiricalTail k (fun i => a_k i / Real.sqrt (k : ℝ)) z :=
          tallEmpiricalTail_comp_rev (fun i => a_k i / Real.sqrt (k : ℝ)) z
      _ = tallEmpiricalTail k (tallRankReferenceSample G k (m₀ + 1)) z := by simp_rw [haNorm]
  -- 1. Apply `dysonMotion_ldp_lower` at `x₀`
  have hFlow0Anti : Antitone (fun z : ℝ => ∫ x in Ici z, flow.ρ 0 x) := fun u v huv => by
    have hInt0 : Integrable (flow.ρ 0) volume :=
      integrable_of_continuous_supp (by linarith)
        (flow.hρ_smooth.continuous.comp (continuous_const.prodMk continuous_id)) (flow.hρ_supp 0)
    exact setIntegral_mono_set hInt0.integrableOn (ae_of_all _ fun x => flow.hρ_nonneg 0 x)
      (Eventually.of_forall (Ici_subset_Ici.mpr huv))
  have hνAnti (u : UnitTime) : Antitone (fun z : ℝ => (ν u).real (Ici z)) := by
    haveI : IsFiniteMeasure (ν u) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    exact fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  have hx₀Bnd (i : Fin (m₀ + 1)) : |x₀.val i / Real.sqrt (k : ℝ)| ≤ R₀ + 1 := by
    have hEq : x₀.val i / Real.sqrt (k : ℝ) = tallRankReferenceSample G k (m₀ + 1) i.rev := haNorm i.rev
    rw [hEq]
    have h1 := tallRankReferenceSample_abs_le hL hU hkPos hG hRatio i.rev
    have hMk : M / (k : ℝ) ≤ 1 := by
      rw [div_le_one hkR]
      have hCeil : Nat.ceil M + 1 ≤ k := ((le_max_left _ 1).trans (le_max_right _ _)).trans hkMin
      exact (Nat.le_ceil M).trans (by exact_mod_cast (show Nat.ceil M ≤ k by omega))
    linarith only [h1, hMk, hR₀]
  have hx₀Tailδ₀ : TallTailApprox δ₀
      (tallEmpiricalTail k (fun i => x₀.val i / Real.sqrt (k : ℝ)))
      (fun z => ∫ x in Ici z, flow.ρ 0 x) := by
    rw [hx₀TailEq]
    have h1 : TallTailApprox δ_end (tallEmpiricalTail k (tallRankReferenceSample G k (m₀ + 1)))
        (fun z => (ν unitTimeZero).real (Ici z)) := by
      rw [hReg.start]; exact hRefGTail
    have hTr := h1.trans hEnd0.swap
    refine hTr.mono hFlow0Anti ?_
    have hLe : δ_end ≤ δ₀ / 2 := min_le_left _ _
    linarith only [hLe]
  let B_y : Set (Fin (m₀ + 1) → ℝ) :=
    {y | TallTailApprox η (tallEmpiricalTail k (fun i => y i / Real.sqrt (k : ℝ)))
      (fun z => ∫ x in Ici z, flow.ρ 1 x)}
  have hByMeas : MeasurableSet B_y := by
    have hInt1 : Integrable (flow.ρ 1) volume :=
      integrable_of_continuous_supp (by linarith)
        (flow.hρ_smooth.continuous.comp (continuous_const.prodMk continuous_id)) (flow.hρ_supp 1)
    let μf1 : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (flow.ρ 1 x))
    have hμf1Fin : μf1 univ ≠ ∞ := by
      dsimp only [μf1]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hInt1 (ae_of_all _ fun x => flow.hρ_nonneg 1 x)]
      exact ENNReal.ofReal_ne_top
    have hTailEq : (fun z => ∫ x in Ici z, flow.ρ 1 x) = fun z => μf1.real (Ici z) := by
      funext z; dsimp only [μf1]
      rw [measureReal_def, withDensity_apply _ measurableSet_Ici,
        ← ofReal_integral_eq_lintegral_ofReal hInt1.integrableOn (ae_of_all _ fun x => flow.hρ_nonneg 1 x),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => flow.hρ_nonneg 1 x)]
    have hCl := (isClosed_tallEmpiricalTailApprox (n := m₀ + 1) k η μf1 hμf1Fin).preimage
      (continuous_pi fun i : Fin (m₀ + 1) => (continuous_apply i).div_const (Real.sqrt (k : ℝ)))
    simpa only [B_y, hTailEq, preimage_setOf_eq] using hCl.measurableSet
  have hLdpLower : ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε / 4))) ≤
      dysonMotionMeasure 1 x₀ B_y :=
    hLdp k (((le_max_left K_ldp K_tail).trans (le_max_left _ _)).trans hkMin) hkPos (m₀ + 1) hRatio x₀ hx₀Bnd hx₀Tailδ₀
  -- 2. Define the discrete tube event `A_k` and apply `dysonChain_ldp_upper`
  let A_k : Set (Fin N → Fin (m₀ + 1) → ℝ) :=
    {z | ∀ m : Fin N, TallTailApprox (5 * η)
      (tallEmpiricalTail k (fun i => z m i / Real.sqrt (k : ℝ)))
      (fun r => (ν (clampUnitTime (((m.val + 1 : ℕ) : ℝ) / (N : ℝ)))).real (Ici r))}
  have hAkMeas : MeasurableSet A_k := by
    have hEq : A_k = ⋂ m : Fin N, (fun z : Fin N → Fin (m₀ + 1) → ℝ => fun i => z m i / Real.sqrt (k : ℝ)) ⁻¹'
        {v : Fin (m₀ + 1) → ℝ | TallTailApprox (5 * η) (tallEmpiricalTail k v)
          (fun r => (ν (clampUnitTime (((m.val + 1 : ℕ) : ℝ) / (N : ℝ)))).real (Ici r))} := by
      ext z; simp [A_k]
    rw [hEq]
    refine MeasurableSet.iInter fun m => ?_
    have hFin : ν (clampUnitTime (((m.val + 1 : ℕ) : ℝ) / (N : ℝ))) univ ≠ ∞ := by
      rw [hReg.total]; exact ENNReal.ofReal_ne_top
    exact ((isClosed_tallEmpiricalTailApprox k (5 * η) _ hFin).preimage
      (continuous_pi fun i => ((continuous_apply i).comp (continuous_apply m)).div_const _)).measurableSet
  have hx₀Tail5η : TallTailApprox (5 * η)
      (tallEmpiricalTail k (fun i => x₀.val i / Real.sqrt (k : ℝ)))
      (fun r => (ν unitTimeZero).real (Ici r)) := by
    rw [hx₀TailEq, hReg.start]
    refine hRefGTail.mono (by rw [← hReg.start]; exact hνAnti unitTimeZero) ?_
    have hLe : δ_end ≤ η := min_le_right _ _
    linarith only [hLe, hηPos]
  have hNPos : 0 < N := by omega
  have hNRPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNPos
  have hΔPos : 0 < 1 / (N : ℝ) := by positivity
  have hΔLe1 : 1 / (N : ℝ) ≤ 1 := (div_le_one hNRPos).mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hChainUpper := dysonChain_ldp_upper (n := m₀ + 1) (k := k) (N := N) hkPos hkn hΔPos hΔLe1
    Φ x₀ hAkMeas (α := matytsinDualJ ν φ - ε / 4)
    (fun z hz => by
      have h1 := hDiscLower hkPos hRatio x₀.val z hx₀Tail5η hz
      linarith only [h1])
  -- 3. Disintegrate `dysonChainMeasure N (1/N) x₀ A_k` via `dysonChainMeasure_bridge_disintegration`
  have hDisint :
      (∫⁻ y, (∫⁻ p, A_k.indicator (1 : (Fin N → Fin (m₀ + 1) → ℝ) → ℝ≥0∞)
            (bridgeMeshWithEnd N (by omega) p y) ∂nonintersectingUnitBridgeMeasure x₀_vec y)
        ∂dysonMotionMeasure 1 x₀) =
      dysonChainMeasure N (1 / (N : ℝ)) x₀.val A_k := by
    have h1 := dysonChainMeasure_bridge_disintegration (n := m₀ + 1) hN2 hx₀Strict
      (A_k.indicator (1 : (Fin N → Fin (m₀ + 1) → ℝ) → ℝ≥0∞)) (measurable_const.indicator hAkMeas)
    rwa [lintegral_indicator_one hAkMeas] at h1
  -- For every `y ∈ B_y` with `StrictMono y`, bridge tail transfer gives inner probability `≥ 1/2`!
  have hInnerGe (y : Fin (m₀ + 1) → ℝ) (hyB : y ∈ B_y) (hyStrict : StrictMono y) :
      ENNReal.ofReal (1 / 2) ≤
        ∫⁻ p, A_k.indicator (1 : (Fin N → Fin (m₀ + 1) → ℝ) → ℝ≥0∞)
          (bridgeMeshWithEnd N (by omega) p y) ∂nonintersectingUnitBridgeMeasure x₀_vec y := by
    have hyB' : TallTailApprox η (tallEmpiricalTail k (fun i => y i / Real.sqrt (k : ℝ)))
        (fun z => ∫ x in Ici z, flow.ρ 1 x) := hyB
    let b_y : Fin (m₀ + 1) → ℝ := y ∘ Fin.rev
    have hbyStrict : StrictAnti b_y := fun _ _ hij => hyStrict (Fin.rev_lt_rev.mpr hij)
    have hbyTail : TallTailApprox (3 * η)
        (tallEmpiricalTail k (fun i => b_y i / Real.sqrt (k : ℝ)))
        (tallEmpiricalTail k (fun i => b_k i / Real.sqrt (k : ℝ))) := by
      have h1 : TallTailApprox η (tallEmpiricalTail k (fun i => b_y i / Real.sqrt (k : ℝ)))
          (fun z => ∫ x in Ici z, flow.ρ 1 x) := by
        have hRev : tallEmpiricalTail k (fun i => b_y i / Real.sqrt (k : ℝ)) =
            tallEmpiricalTail k (fun i => y i / Real.sqrt (k : ℝ)) :=
          funext fun z => tallEmpiricalTail_comp_rev (fun i => y i / Real.sqrt (k : ℝ)) z
        rw [hRev]; exact hyB'
      have h2 : TallTailApprox η (fun z => (ν unitTimeOne).real (Ici z))
          (tallEmpiricalTail k (fun i => b_k i / Real.sqrt (k : ℝ))) := by
        rw [hReg.finish]
        simpa only [hbNorm] using hRefHTail.swap
      have hTr := (h1.trans hEnd1).trans h2
      refine hTr.mono (tallEmpiricalTail_antitone k _) ?_
      have hLe : δ_end ≤ η := min_le_right _ _
      linarith only [hLe, hηPos]
    have hTailMass (t : UnitTime) (z : ℝ) : (ν t).real (Ici z) ∈ Icc 0 (((m₀ + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      haveI : IsFiniteMeasure (ν t) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
      refine ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq ?_⟩
      rw [hMass, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
    obtain ⟨G_y, hGyMeas, hGyPr, hGyGood⟩ := freeBridge_uniform_tail_transfer
      (a := a_k) (b := b_y) (a' := a_k) (b' := b_k) (S := Real.sqrt (k : ℝ))
      (η := 3 * η) (β := η) (θ := 5 * η)
      hkPos hS_pos (by positivity) hηPos.le (by linarith)
      haStrict hbyStrict haStrict hbStrict
      (tallTailApprox_refl_of_antitone (tallEmpiricalTail_antitone k _) (by positivity))
      hbyTail hνAnti hTailMass hEMeas
      (fun p hp => by
        obtain ⟨hp1, hp2⟩ := hEGood p hp
        refine ⟨hp1, fun t => ?_⟩
        have hS' : tallBridgeHeightScale (kSeq j) = Real.sqrt (k : ℝ) := hS_eq
        simpa only [hS'] using hp2 t)
    haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure a_k b_y) :=
      freeOrderedBridgeMeasure_isProbability haStrict hbyStrict
    have hGyGe : ENNReal.ofReal (1 / 2) ≤ freeOrderedBridgeMeasure a_k b_y G_y := by
      have hComp : (freeOrderedBridgeMeasure a_k b_y).real G_yᶜ ≤ 1 / 2 := hGyPr.trans (by linarith only [hEPr])
      have hAdd := measureReal_add_measureReal_compl (μ := freeOrderedBridgeMeasure a_k b_y) hGyMeas
      rw [measureReal_univ_eq_one] at hAdd
      have hReal : (1 / 2 : ℝ) ≤ (freeOrderedBridgeMeasure a_k b_y).real G_y := by linarith only [hAdd, hComp]
      rw [measureReal_def] at hReal
      exact (ENNReal.ofReal_le_ofReal hReal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    have hRevLaw : freeOrderedBridgeMeasure a_k b_y =
        (nonintersectingUnitBridgeMeasure x₀_vec y).map reverseBlock := by
      have h1 := freeOrderedBridgeMeasure_eq_nonintersecting_map_rev haStrict hbyStrict
      have hbyRev : b_y ∘ Fin.rev = y := funext fun i => by simp [b_y]
      rwa [hbyRev] at h1
    rw [hRevLaw, Measure.map_apply (continuous_reverseBlock m₀).measurable hGyMeas] at hGyGe
    -- Every `p ∈ reverseBlock ⁻¹' G_y` maps into `A_k` under `bridgeMeshWithEnd`!
    have hSub : reverseBlock ⁻¹' G_y ⊆ {p : BridgeFamily (m₀ + 1) | bridgeMeshWithEnd N (by omega) p y ∈ A_k} := by
      intro p hp
      have hqGood := (hGyGood (reverseBlock p) hp).2
      intro m
      dsimp only [bridgeMeshWithEnd]
      by_cases hm : m.val < N - 1
      · rw [dif_pos hm]
        let t_m : UnitTime := heatMeshTime ((N - 1) + 1) (⟨m.val, hm⟩ : Fin (N - 1)).succ.castSucc
        have hTmEq : t_m = clampUnitTime (((m.val + 1 : ℕ) : ℝ) / (N : ℝ)) := by
          apply Subtype.ext
          have h01 : ((m.val + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hNRPos).mpr (by exact_mod_cast m.isLt)⟩
          rw [clampUnitTime_eq h01]
          change (((m.val + 1 : ℕ) : ℝ) / (((N - 1 + 1 : ℕ) : ℝ))) = ((m.val + 1 : ℕ) : ℝ) / (N : ℝ)
          rw [show N - 1 + 1 = N by omega]
        have hAtTm := hqGood t_m
        rw [hTmEq] at hAtTm
        have hEqArr : (fun i : Fin (m₀ + 1) => independentBridgeMeshPositions (N - 1) p ⟨m.val, hm⟩ i / Real.sqrt (k : ℝ)) =
            fun i => reverseBlock p i.rev t_m / Real.sqrt (k : ℝ) := by
          funext i
          simp only [independentBridgeMeshPositions, bridgeMeshPositions, reverseBlock, Fin.rev_rev, t_m]
        have hRevEq : tallEmpiricalTail k (fun i => reverseBlock p i.rev t_m / Real.sqrt (k : ℝ)) =
            tallEmpiricalTail k (fun i => reverseBlock p i t_m / Real.sqrt (k : ℝ)) :=
          funext fun z => tallEmpiricalTail_comp_rev (fun i => reverseBlock p i t_m / Real.sqrt (k : ℝ)) z
        rw [hEqArr, hRevEq, hTmEq]
        exact hAtTm
      · rw [dif_neg hm]
        have hmLast : m.val + 1 = N := by omega
        have hClamp1 : clampUnitTime (((m.val + 1 : ℕ) : ℝ) / (N : ℝ)) = unitTimeOne := by
          rw [hmLast, div_self hNRPos.ne', clampUnitTime_of_one_le le_rfl]
        rw [hClamp1]
        have hTr := hyB'.trans hEnd1
        refine hTr.mono (hνAnti unitTimeOne) ?_
        have hLe : δ_end ≤ η := min_le_right _ _
        linarith only [hLe, hηPos]
    calc ENNReal.ofReal (1 / 2)
        ≤ nonintersectingUnitBridgeMeasure x₀_vec y (reverseBlock ⁻¹' G_y) := hGyGe
      _ = ∫⁻ p in reverseBlock ⁻¹' G_y, 1 ∂nonintersectingUnitBridgeMeasure x₀_vec y := by
          rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ p in reverseBlock ⁻¹' G_y,
            A_k.indicator (1 : (Fin N → Fin (m₀ + 1) → ℝ) → ℝ≥0∞)
              (bridgeMeshWithEnd N (by omega) p y) ∂nonintersectingUnitBridgeMeasure x₀_vec y := by
          refine setLIntegral_mono' ((continuous_reverseBlock m₀).measurable hGyMeas) fun p hp => ?_
          rw [Set.indicator_of_mem (show bridgeMeshWithEnd N (by omega) p y ∈ A_k from hSub hp), Pi.one_apply]
      _ ≤ ∫⁻ p, A_k.indicator (1 : (Fin N → Fin (m₀ + 1) → ℝ) → ℝ≥0∞)
            (bridgeMeshWithEnd N (by omega) p y) ∂nonintersectingUnitBridgeMeasure x₀_vec y :=
          setLIntegral_le_lintegral _ _
  -- 4. Combine lower and upper bounds on `dysonChainMeasure N (1/N) x₀ A_k`!
  have hChainLower :
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε / 4))) ≤
        dysonChainMeasure N (1 / (N : ℝ)) x₀.val A_k := by
    rw [← hDisint]
    have hStep1 : ENNReal.ofReal (1 / 2) * dysonMotionMeasure 1 x₀ B_y ≤
        ∫⁻ y, (∫⁻ p, A_k.indicator (1 : (Fin N → Fin (m₀ + 1) → ℝ) → ℝ≥0∞)
              (bridgeMeshWithEnd N (by omega) p y) ∂nonintersectingUnitBridgeMeasure x₀_vec y)
          ∂dysonMotionMeasure 1 x₀ := by
      calc ENNReal.ofReal (1 / 2) * dysonMotionMeasure 1 x₀ B_y
          = ∫⁻ _ in B_y, ENNReal.ofReal (1 / 2) ∂dysonMotionMeasure 1 x₀ := (setLIntegral_const _ _).symm
        _ = ∫⁻ y, B_y.indicator (fun _ => ENNReal.ofReal (1 / 2)) y ∂dysonMotionMeasure 1 x₀ :=
            (lintegral_indicator hByMeas _).symm
        _ ≤ ∫⁻ y, (∫⁻ p, A_k.indicator (1 : (Fin N → Fin (m₀ + 1) → ℝ) → ℝ≥0∞)
                (bridgeMeshWithEnd N (by omega) p y) ∂nonintersectingUnitBridgeMeasure x₀_vec y)
              ∂dysonMotionMeasure 1 x₀ := by
            refine lintegral_mono_ae ((ae_strictMono_dysonMotionMeasure 1 x₀).mono fun y hyStrict => ?_)
            by_cases hyB : y ∈ B_y
            · rw [indicator_of_mem hyB]; exact hInnerGe y hyB hyStrict
            · rw [indicator_of_notMem hyB]; exact bot_le
    calc ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε / 4)))
        = ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε / 4))) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 2) * dysonMotionMeasure 1 x₀ B_y := mul_le_mul_right hLdpLower _
      _ ≤ _ := hStep1
  have hBoth := hChainLower.trans hChainUpper
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)] at hBoth
  have hE_le : (∑ m : Fin N, ((k : ℝ) ^ 2 * dysonOneStepErr (((m₀ + 1 : ℕ) : ℝ) / (k : ℝ)) (1 / (N : ℝ)) (Φ m) +
        dysonOneStepTailErr (((m₀ + 1 : ℕ) : ℝ) / (k : ℝ)) (1 / (N : ℝ)) (Φ m))) ≤
      (k : ℝ) ^ 2 * (ε / 8) + C_tail := by
    rw [hMass, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hStep8 : ∑ m : Fin N, dysonOneStepErr M (1 / (N : ℝ)) (Φ m) ≤ ε / 8 := by linarith only [hStepErr]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hStep8 (sq_nonneg _)) C_tail
  have hQuarter : (1 / 4 : ℝ) * Real.exp (-((k : ℝ) ^ 2) * (dysonFlowAction flow + ε / 4)) =
      Real.exp (-Real.log 4 + -((k : ℝ) ^ 2) * (dysonFlowAction flow + ε / 4)) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  rw [hQuarter, Real.exp_le_exp] at hBoth
  have hKsqBig : C_tail + Real.log 4 < (k : ℝ) ^ 2 * (ε / 4) := by
    have hKtailLe : (K_tail : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast ((le_max_right K_ldp K_tail).trans (le_max_left _ _)).trans hkMin
    have hSqrtLt : Real.sqrt (max ((C_tail + Real.log 4 + 1) / (ε / 4)) 0) < (k : ℝ) :=
      hKtail.trans_le hKtailLe
    have hSqLt : max ((C_tail + Real.log 4 + 1) / (ε / 4)) 0 < (k : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hSqrtLt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (le_max_right _ _)] at h1
    have hDivLt : (C_tail + Real.log 4 + 1) / (ε / 4) < (k : ℝ) ^ 2 := (le_max_left _ 0).trans_lt hSqLt
    have hMul := (div_lt_iff₀ (by positivity : 0 < ε / 4)).mp hDivLt
    linarith only [hMul]
  have hDiffLe : (k : ℝ) ^ 2 * (matytsinDualJ ν φ - dysonFlowAction flow - ε) < 0 := by
    have hAlg : (k : ℝ) ^ 2 * (matytsinDualJ ν φ - dysonFlowAction flow - ε) =
        -(k : ℝ) ^ 2 * (dysonFlowAction flow + ε / 4) + (k : ℝ) ^ 2 * (matytsinDualJ ν φ - ε / 4) -
        (k : ℝ) ^ 2 * (ε / 8) - (k : ℝ) ^ 2 * (ε / 4) - (k : ℝ) ^ 2 * (ε / 8) := by ring
    have hSlack : 0 < (k : ℝ) ^ 2 * (ε / 8) := by positivity
    linarith only [hBoth, hE_le, hKsqBig, hAlg, hSlack]
  by_contra! hGt
  have hPos : 0 < (k : ℝ) ^ 2 * (matytsinDualJ ν φ - dysonFlowAction flow - ε) :=
    mul_pos (sq_pos_of_pos hkR) (by linarith only [hGt])
  linarith only [hDiffLe, hPos]


/-! ### Part 4: Displacement Geodesic, Midpoint Strict Convexity, and Strict-Slope Uniqueness -/

/-- Helper: measurable, pointwise bounded, compactly supported density of
`tallRankProfileMeasure (strictSlopeProfile δ G) (L^(3/2))`. -/
theorem cleanStrictSlopeDensity {L U δ : ℝ} {G : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ)
    (hG : TallRectangleEndpointProfile L U G) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    let R : ℝ := (U + 2 * δ * L ^ (1 / 2 : ℝ)) * L + (U + 2 * δ * L ^ (1 / 2 : ℝ)) + 1
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ Integrable ρ volume ∧
      tallRankProfileMeasure (strictSlopeProfile δ G) M =
        volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
      (∀ x : ℝ, 0 ≤ ρ x ∧ ρ x ≤ 1 / δ) ∧
      (∀ x : ℝ, R < |x| → ρ x = 0) := by
  intro M R
  obtain ⟨ρ_raw, hRawInt, hRawWD, hRawBnd, hRawSupp⟩ :=
    tallRankProfileMeasure_density_of_strictSlope hL hU hδ hG
  let ρ_mk : ℝ → ℝ := hRawInt.aestronglyMeasurable.mk ρ_raw
  have hMkMeas : Measurable ρ_mk := hRawInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hMkAE : ρ_raw =ᵐ[volume] ρ_mk := hRawInt.aestronglyMeasurable.ae_eq_mk
  let ρ : ℝ → ℝ := fun x => if |x| ≤ R then max 0 (min (ρ_mk x) (1 / δ)) else 0
  have hρMeas : Measurable ρ :=
    Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
      (measurable_const.max (hMkMeas.min measurable_const)) measurable_const
  have hAE : ρ =ᵐ[volume] ρ_raw := by
    filter_upwards [hMkAE] with x hx
    dsimp only [ρ]
    by_cases hR : |x| ≤ R
    · rw [if_pos hR, ← hx, min_eq_left (hRawBnd x).2, max_eq_right (hRawBnd x).1]
    · rw [if_neg hR, hRawSupp x (lt_of_not_ge hR)]
  refine ⟨ρ, hρMeas, hRawInt.congr hAE.symm, ?_, ?_, ?_⟩
  · rw [hRawWD]
    exact withDensity_congr_ae (hAE.symm.mono fun x hx => congrArg ENNReal.ofReal hx)
  · intro x; dsimp only [ρ]
    split_ifs
    · exact ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
    · exact ⟨le_rfl, by positivity⟩
  · intro x hx; dsimp only [ρ]; rw [if_neg (not_le.mpr hx)]

set_option maxHeartbeats 5200000 in
/-- Helper: displacement-interpolation geodesic `μ_geo(t) = tallRankProfileMeasure ((1-t)G_δ + t H_δ) M`
satisfies `TallBridgeRegularLimit L G_δ H_δ μ_geo`, has cubic-integrable density, and has
uniformly bounded Benamou–Brenier dual `≤ 2 * M * R_end ^ 2`. -/
theorem geodesicProfile_regularLimit_and_action {L U δ : ℝ} {G H : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H) :
    let M : ℝ := L ^ (3 / 2 : ℝ)
    let U' : ℝ := U + 2 * δ * L ^ (1 / 2 : ℝ)
    let R_end : ℝ := U' * L + U' + 1
    let G_δ := strictSlopeProfile δ G
    let H_δ := strictSlopeProfile δ H
    ∃ μ_geo : UnitTime → Measure ℝ,
      TallBridgeRegularLimit L G_δ H_δ μ_geo ∧
      Integrable (fun p : ℝ × ℝ => (regularLimitDensity μ_geo p.1 p.2) ^ 3)
        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
      ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual μ_geo ψ ≤ 2 * M * R_end ^ 2 := by
  intro M U' R_end G_δ H_δ
  have hL0 : 0 < L := by linarith
  have hM1 : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hU'0 : 0 ≤ U' := by dsimp only [U']; positivity
  have hRendPos : 0 < R_end := by dsimp only [R_end]; positivity
  have hGδ := tallRectangleEndpointProfile_strictSlope hL hU hδ hG
  have hHδ := tallRectangleEndpointProfile_strictSlope hL hU hδ hH
  let X (t r : ℝ) : ℝ := (1 - t) * G_δ r + t * H_δ r
  let μ_geo (t : UnitTime) : Measure ℝ := tallRankProfileMeasure (X (t : ℝ)) M
  have hXContOn (t : ℝ) : ContinuousOn (X t) (Icc 0 M) :=
    (continuousOn_const.mul hGδ.1).add (continuousOn_const.mul hHδ.1)
  have hXMeas (t : ℝ) := measurable_tallRankProfile_of_continuousOn hM0.le (hXContOn t)
  have hXRange (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Icc 0 M) :
      X t r ∈ Icc (-R_end) R_end := by
    have hGr := hGδ.2.2.1 r hr
    have hHr := hHδ.2.2.1 r hr
    have h1 : -U' * L ≤ X t r := by dsimp only [X]; nlinarith [ht.1, ht.2, hGr.1, hHr.1]
    have h2 : X t r ≤ U' := by dsimp only [X]; nlinarith [ht.1, ht.2, hGr.2, hHr.2]
    dsimp only [R_end]; exact ⟨by nlinarith [hU'0, hL], by nlinarith [hU'0, hL]⟩
  have hXSlope (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {r s : ℝ}
      (hr : r ∈ Icc 0 M) (hs : s ∈ Icc 0 M) (hrs : r ≤ s) :
      δ * (s - r) ≤ X t r - X t s := by
    have h1 : G s ≤ G r := hG.2.1 hr hs hrs
    have h2 : H s ≤ H r := hH.2.1 hr hs hrs
    have hGd : δ * (s - r) ≤ G_δ r - G_δ s := by dsimp only [G_δ, strictSlopeProfile]; linarith only [h1]
    have hHd : δ * (s - r) ≤ H_δ r - H_δ s := by dsimp only [H_δ, strictSlopeProfile]; linarith only [h2]
    have hEq : X t r - X t s = (1 - t) * (G_δ r - G_δ s) + t * (H_δ r - H_δ s) := by dsimp only [X]; ring
    rw [hEq]; nlinarith [ht.1, ht.2, hGd, hHd]
  have hTot (t : UnitTime) : μ_geo t univ = ENNReal.ofReal M := by
    have hFin : μ_geo t univ ≠ ∞ := by
      dsimp only [μ_geo]; unfold tallRankProfileMeasure
      rw [Measure.map_apply (hXMeas t) MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hFin]
    exact congrArg ENNReal.ofReal (tallRankProfileMeasure_total hM0.le (hXMeas t))
  have hSupp (t : UnitTime) : μ_geo t (Icc (-R_end) R_end)ᶜ = 0 :=
    tallRankProfileMeasure_supported (hXMeas t) (hXRange t t.property)
  -- Integral formula: `∫ x, f x ∂μ_geo t = ∫ r in Ioc 0 M, f (X t r)` for any continuous `f`
  have hIntEq (t : UnitTime) {f : ℝ → ℝ} (hf : Continuous f) :
      (∫ x, f x ∂μ_geo t) = ∫ r in Ioc 0 M, f (X (t : ℝ) r) := by
    dsimp only [μ_geo]; unfold tallRankProfileMeasure
    rw [integral_map (hXMeas t).aemeasurable hf.aestronglyMeasurable]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    change f (X (t : ℝ) (max 0 (min r M))) = f (X (t : ℝ) r)
    rw [min_eq_left hr.2, max_eq_right hr.1.le]
  -- Lipschitz tail bound `≤ 1 / δ` for every `t : UnitTime`
  have hTailLip (t : UnitTime) (x y : ℝ) (hxy : x ≤ y) :
      (μ_geo t).real (Ici x) - (μ_geo t).real (Ici y) ≤ (1 / δ) * (y - x) := by
    let Sx : Set ℝ := {r | r ∈ Ioc 0 M ∧ x ≤ X t r}
    let Sy : Set ℝ := {r | r ∈ Ioc 0 M ∧ y ≤ X t r}
    let S : Set ℝ := {r | r ∈ Ioc 0 M ∧ x ≤ X t r ∧ X t r < y}
    have hPre : (μ_geo t).real (Ici x) - (μ_geo t).real (Ici y) = volume.real S := by
      dsimp only [μ_geo]
      rw [tallRankProfileMeasure_tail (hXMeas t), tallRankProfileMeasure_tail (hXMeas t)]
      have hDisj : Disjoint S Sy := Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h2.2 h1.2.2
      have hUn : S ∪ Sy = Sx := by
        ext r; simp only [mem_union, S, Sy, Sx, mem_setOf_eq]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2⟩
          · exact ⟨h1, hxy.trans h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hlt : X t r < y
          · exact Or.inl ⟨h1, h2, hlt⟩
          · exact Or.inr ⟨h1, le_of_not_gt hlt⟩
      have hSyMeas : MeasurableSet Sy := by
        have hEq : Sy = Ioc 0 M ∩ (fun r => X t (max 0 (min r M))) ⁻¹' Ici y := by
          ext r; simp only [Sy, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici]
          constructor
          · rintro ⟨hr, hy⟩; rw [min_eq_left hr.2, max_eq_right hr.1.le]; exact ⟨hr, hy⟩
          · rintro ⟨hr, hy⟩; rw [min_eq_left hr.2, max_eq_right hr.1.le] at hy; exact ⟨hr, hy⟩
        rw [hEq]; exact measurableSet_Ioc.inter ((hXMeas t) measurableSet_Ici)
      have hSubS : S ⊆ Ioc 0 M := fun _ hr => hr.1
      have hSubSy : Sy ⊆ Ioc 0 M := fun _ hr => hr.1
      have hVolFin : volume (Ioc 0 M) < ∞ := measure_Ioc_lt_top
      have hSFin : volume S ≠ ∞ := ((measure_mono hSubS).trans_lt hVolFin).ne
      have hSyFin : volume Sy ≠ ∞ := ((measure_mono hSubSy).trans_lt hVolFin).ne
      have hAdd := measureReal_union (μ := volume) hDisj hSyMeas hSFin hSyFin
      rw [hUn] at hAdd; linarith only [hAdd]
    rw [hPre]
    by_cases hNe : S.Nonempty
    · have hBddLo : BddBelow S := ⟨0, fun r hr => hr.1.1.le⟩
      have hBddHi : BddAbove S := ⟨M, fun r hr => hr.1.2⟩
      have hSub : S ⊆ Icc (sInf S) (sSup S) := fun r hr => ⟨csInf_le hBddLo hr, le_csSup hBddHi hr⟩
      have hInfLe : sInf S ≤ sSup S := by obtain ⟨r0, hr0⟩ := hNe; exact (csInf_le hBddLo hr0).trans (le_csSup hBddHi hr0)
      have hDiam : sSup S - sInf S ≤ (1 / δ) * (y - x) := by
        have hPair (r s : ℝ) (hr : r ∈ S) (hs : s ∈ S) : s - r ≤ (1 / δ) * (y - x) := by
          by_cases hrs : r ≤ s
          · have h1 := hXSlope t t.property (Ioc_subset_Icc_self hr.1) (Ioc_subset_Icc_self hs.1) hrs
            have h2 : X t r - X t s ≤ y - x := by linarith only [hr.2.2, hs.2.1]
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith only [h1, h2]
          · have h1 : 0 ≤ (1 / δ) * (y - x) := mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
            linarith only [hrs, h1]
        have hUp (s : ℝ) (hs : s ∈ S) : s - (1 / δ) * (y - x) ≤ sInf S :=
          le_csInf hNe fun r hr => by linarith only [hPair r s hr hs]
        have hSup : sSup S ≤ sInf S + (1 / δ) * (y - x) := csSup_le hNe fun s hs => by linarith only [hUp s hs]
        linarith only [hSup]
      calc volume.real S ≤ volume.real (Icc (sInf S) (sSup S)) := measureReal_mono hSub measure_Icc_lt_top.ne
        _ = sSup S - sInf S := by rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hInfLe)]
        _ ≤ (1 / δ) * (y - x) := hDiam
    · rw [Set.not_nonempty_iff_eq_empty.mp hNe, measureReal_empty]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
  -- Construct `TallBridgeRegularLimit L G_δ H_δ μ_geo`!
  have hReg : TallBridgeRegularLimit L G_δ H_δ μ_geo := by
    refine ⟨hTot, ?_, ?_, ?_, ⟨R_end, hRendPos, hSupp⟩, ?_, ?_⟩
    · dsimp only [μ_geo, X]; congr 1; funext r; change (1 - (0 : ℝ)) * G_δ r + (0 : ℝ) * H_δ r = G_δ r; ring
    · dsimp only [μ_geo, X]; congr 1; funext r; change (1 - (1 : ℝ)) * G_δ r + (1 : ℝ) * H_δ r = H_δ r; ring
    · intro f
      simp_rw [hIntEq _ f.continuous]
      refine continuous_of_dominated (μ := volume.restrict (Ioc 0 M)) (bound := fun _ => ‖f‖)
        (fun t => (f.continuous.comp_continuousOn ((hXContOn t).mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
        (fun _ => ae_of_all _ fun r => f.norm_coe_le_norm _)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r _ =>
        f.continuous.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
    · refine ⟨2 * R_end + 1, by positivity, fun s t z => ?_⟩
      let η : ℝ := (2 * R_end + 1) * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ)
      have hηNN : 0 ≤ η := by dsimp only [η]; positivity
      have hDiffLe : |(t : ℝ) - (s : ℝ)| ≤ |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) := by
        have hd0 : 0 ≤ |(t : ℝ) - (s : ℝ)| := abs_nonneg _
        have hd1 : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
          rw [abs_le]; exact ⟨by linarith [s.property.2, t.property.1], by linarith [s.property.1, t.property.2]⟩
        conv_lhs => rw [← Real.rpow_one |(t : ℝ) - (s : ℝ)|]
        exact Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 (by norm_num) (by norm_num)
      have hXClose (r : ℝ) (hr : r ∈ Icc 0 M) : |X t r - X s r| ≤ η := by
        have hEq : X t r - X s r = ((t : ℝ) - (s : ℝ)) * (H_δ r - G_δ r) := by dsimp only [X]; ring
        rw [hEq, abs_mul]
        have hGr := hXRange 0 ⟨le_rfl, zero_le_one⟩ r hr
        have hHr := hXRange 1 ⟨zero_le_one, le_rfl⟩ r hr
        have hGabs : |G_δ r| ≤ R_end := abs_le.mpr (by simpa [X] using hGr)
        have hHabs : |H_δ r| ≤ R_end := abs_le.mpr (by simpa [X] using hHr)
        have hHG : |H_δ r - G_δ r| ≤ 2 * R_end := (abs_sub _ _).trans (by linarith)
        calc |(t : ℝ) - (s : ℝ)| * |H_δ r - G_δ r|
            ≤ |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) * (2 * R_end) :=
              mul_le_mul hDiffLe hHG (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
          _ ≤ (2 * R_end + 1) * |(t : ℝ) - (s : ℝ)| ^ (1 / 3 : ℝ) := by
              nlinarith [Real.rpow_nonneg (abs_nonneg ((t : ℝ) - (s : ℝ))) (1 / 3 : ℝ)]
      have hFinSet (A : Set ℝ) (hA : A ⊆ Ioc 0 M) : volume A ≠ ∞ :=
        ne_of_lt ((measure_mono hA).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
      dsimp only [μ_geo]
      rw [tallRankProfileMeasure_tail (hXMeas s), tallRankProfileMeasure_tail (hXMeas t),
        tallRankProfileMeasure_tail (hXMeas t)]
      constructor
      · have hSub1 : {r ∈ Ioc 0 M | z + η ≤ X t r} ⊆ {r ∈ Ioc 0 M | z ≤ X s r} := fun r hr =>
          ⟨hr.1, by have := (abs_le.mp (hXClose r (Ioc_subset_Icc_self hr.1))).2; linarith only [hr.2, this]⟩
        exact (sub_le_self _ hηNN).trans (measureReal_mono hSub1 (hFinSet _ fun _ h => h.1))
      · have hSub2 : {r ∈ Ioc 0 M | z ≤ X s r} ⊆ {r ∈ Ioc 0 M | z - η ≤ X t r} := fun r hr =>
          ⟨hr.1, by have := (abs_le.mp (hXClose r (Ioc_subset_Icc_self hr.1))).1; linarith only [hr.2, this]⟩
        exact (measureReal_mono hSub2 (hFinSet _ fun _ h => h.1)).trans (le_add_of_nonneg_right hηNN)
    · intro _ _
      refine ⟨1 / δ, by positivity, fun t _ _ => ?_⟩
      haveI : IsFiniteMeasure (μ_geo t) := ⟨by rw [hTot t]; exact ENNReal.ofReal_lt_top⟩
      let T (z : ℝ) : ℝ := (μ_geo t).real (Ici z)
      have hAnti : Antitone T := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
      have hLeft (x : ℝ) (hx : x ≤ -R_end) : T x = M := by
        have hComp : (Ici x)ᶜ ⊆ (Icc (-R_end) R_end)ᶜ := fun z hz hIn => hz (hx.trans hIn.1)
        have h0 : μ_geo t (Ici x)ᶜ = 0 := measure_mono_null hComp (hSupp t)
        have hAdd := measure_add_measure_compl (μ := μ_geo t) measurableSet_Ici (s := Ici x)
        rw [h0, add_zero, hTot t] at hAdd
        dsimp only [T]; rw [measureReal_def, hAdd, ENNReal.toReal_ofReal hM0.le]
      have hRight (x : ℝ) (hx : R_end ≤ x) : T x = 0 := by
        have hGt (w : ℝ) (hw : R_end < w) : T w = 0 := by
          have hSub : Ici w ⊆ (Icc (-R_end) R_end)ᶜ := fun z hz hIn => by linarith [mem_Ici.mp hz, hIn.2]
          dsimp only [T]; rw [measureReal_def, measure_mono_null hSub (hSupp t), ENNReal.toReal_zero]
        by_cases hEq : x = R_end
        · subst hEq; apply le_antisymm _ ENNReal.toReal_nonneg; by_contra! hPos
          let h : ℝ := δ * T R_end / 2
          have hhPos : 0 < h := div_pos (mul_pos hδ hPos) (by norm_num)
          have h1 : T R_end - T (R_end + h) ≤ (1 / δ) * (R_end + h - R_end) :=
            hTailLip t R_end (R_end + h) (by linarith)
          rw [hGt (R_end + h) (by linarith), sub_zero, add_sub_cancel_left] at h1
          have h2 : (1 / δ) * h = T R_end / 2 := by dsimp only [h]; field_simp [hδ.ne']
          dsimp only [T] at h1 h2; rw [measureReal_def] at h1 h2; linarith only [h1, h2, hPos]
        · exact hGt x (lt_of_le_of_ne hx (Ne.symm hEq))
      obtain ⟨μ', ρ', _, hUniv', hTail', _, hρInt, hρWD, hρBnd⟩ :=
        measure_of_lipschitz_antitone_tail hM0.le hRendPos.le (by positivity : (0 : ℝ) ≤ 1 / δ)
          hAnti (hTailLip t) hLeft hRight
      have hEqμ : μ_geo t = μ' := measure_eq_of_tallTailApprox (by rw [hTot t]; exact ENNReal.ofReal_ne_top)
        (by rw [hUniv']; exact ENNReal.ofReal_ne_top) fun ε hε z => by
          dsimp only; rw [hTail' (z + ε), hTail' (z - ε)]
          exact ⟨(sub_le_self _ hε.le).trans (hAnti (by linarith)),
            (hAnti (by linarith)).trans (le_add_of_nonneg_right hε.le)⟩
      exact ⟨ρ', hρInt, by rw [hEqμ, hρWD], hρBnd⟩
  -- Cubic integrability of `regularLimitDensity μ_geo` (uniformly bounded by `1 / δ` on `Ioo 0 1 ×ˢ Icc (-R_end) R_end`)
  have hCubeInt : Integrable (fun p : ℝ × ℝ => (regularLimitDensity μ_geo p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    obtain ⟨hρMeas, hρNN, ⟨R_ρ, _, hρSupp⟩, _, _⟩ := regularLimitDensity_props hL hReg
    have hρBnd (t x : ℝ) : regularLimitDensity μ_geo t x ≤ 1 / δ := by
      unfold regularLimitDensity; split_ifs with ht
      · have hEach (m : ℕ) : ENNReal.ofReal (((m : ℝ) + 1) *
            ((μ_geo (clampUnitTime t)).real (Ici x) -
             (μ_geo (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1))))) ≤ ENNReal.ofReal (1 / δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := hTailLip (clampUnitTime t) x (x + 1 / ((m : ℝ) + 1)) (le_add_of_nonneg_right (by positivity))
          rw [add_sub_cancel_left] at h1
          have hMul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m : ℝ) + 1)
          refine hMul.trans_eq ?_; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
        have hLim : limsup (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) *
            ((μ_geo (clampUnitTime t)).real (Ici x) -
             (μ_geo (clampUnitTime t)).real (Ici (x + 1 / ((m : ℝ) + 1)))))) atTop ≤ ENNReal.ofReal (1 / δ) :=
          limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hEach)
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLim).trans_eq (ENNReal.toReal_ofReal (by positivity))
      · positivity
    let S_box : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Icc (-R_ρ) R_ρ
    have hDom : Integrable (S_box.indicator fun _ => (1 / δ) ^ 3) (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
      have hFin : (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) S_box ≠ ∞ := by
        rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Icc),
          inter_eq_left.mpr (prod_mono le_rfl (subset_univ _)), Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Icc_lt_top.ne
      exact (integrableOn_const (C := (1 / δ) ^ 3) (s := S_box) (hs := hFin)).integrable_indicator
        (measurableSet_Ioo.prod measurableSet_Icc)
    refine hDom.mono' (hρMeas.pow_const 3).aestronglyMeasurable ?_
    refine (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun ⟨t, x⟩ ⟨ht, _⟩ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hρNN t x) 3)]
    by_cases hx : x ∈ Icc (-R_ρ) R_ρ
    · rw [indicator_of_mem (show (t, x) ∈ S_box from ⟨ht, hx⟩)]
      exact pow_le_pow_left₀ (hρNN t x) (hρBnd t x) 3
    · have hNot : (t, x) ∉ S_box := fun h => hx h.2
      rw [indicator_of_notMem hNot]
      have hOut : R_ρ < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]
        rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
      rw [hρSupp t x (Or.inr hOut), zero_pow (by norm_num)]
  -- Benamou–Brenier dual bound `benamouBrenierDual μ_geo ψ ≤ 2 * M * R_end ^ 2` via FTC along `t ↦ X t r`!
  have hBB : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual μ_geo ψ ≤ 2 * M * R_end ^ 2 := by
    intro ψ hψ
    obtain ⟨Bψ, hBψ0, hBψ⟩ := hψ.uniform_bounds
    have hFubini {F : ℝ → ℝ → ℝ} (hFC : Continuous (Function.uncurry F))
        {BF : ℝ} (hBF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |F t x| ≤ BF) :
        (∫ t in (0 : ℝ)..1, ∫ x, F t x ∂μ_geo (clampUnitTime t)) =
          ∫ r in Ioc 0 M, ∫ t in (0 : ℝ)..1, F t (X t r) := by
      have hSliceEq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
          (∫ x, F t x ∂μ_geo (clampUnitTime t)) = ∫ r in Ioc 0 M, F t (X t r) := by
        have hFtC : Continuous (F t) := hFC.comp (continuous_const.prodMk continuous_id)
        rw [hIntEq (clampUnitTime t) hFtC, clampUnitTime_eq (Ioc_subset_Icc_self ht)]
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_fun measurableSet_Ioc hSliceEq]
      have hXJoint : ContinuousOn (fun p : ℝ × ℝ => (p.1, X p.1 p.2)) (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 M) := by
        have hRanks : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 M) (Icc 0 M) :=
          fun _ hp => Ioc_subset_Icc_self hp.2
        exact continuousOn_fst.prodMk
          (((continuousOn_const.sub continuousOn_fst).mul (hGδ.1.comp continuousOn_snd hRanks)).add
            (continuousOn_fst.mul (hHδ.1.comp continuousOn_snd hRanks)))
      have hIntP : Integrable (fun p : ℝ × ℝ => F p.1 (X p.1 p.2))
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc 0 M))) := by
        rw [Measure.prod_restrict]
        have hFin : (volume.prod volume) (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 M) ≠ ∞ := by
          rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
        refine (integrableOn_const (C := max BF 0) (s := Ioc (0 : ℝ) 1 ×ˢ Ioc 0 M) (hs := hFin)).mono'
          (hFC.comp_continuousOn hXJoint |>.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)) ?_
        refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun ⟨t, r⟩ ⟨ht, _⟩ => ?_
        rw [Real.norm_eq_abs]; exact (hBF t (Ioc_subset_Icc_self ht) _).trans (le_max_left _ 0)
      rw [integral_integral_swap (f := fun t r => F t (X t r)) hIntP]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => (intervalIntegral.integral_of_le zero_le_one).symm
    have hE1 : (∫ x, ψ 1 x ∂μ_geo unitTimeOne) = ∫ r in Ioc 0 M, ψ 1 (X 1 r) :=
      hIntEq unitTimeOne (hψ.hCont0.comp (continuous_const.prodMk continuous_id))
    have hE0 : (∫ x, ψ 0 x ∂μ_geo unitTimeZero) = ∫ r in Ioc 0 M, ψ 0 (X 0 r) :=
      hIntEq unitTimeZero (hψ.hCont0.comp (continuous_const.prodMk continuous_id))
    have hET : (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂μ_geo (clampUnitTime t)) =
        ∫ r in Ioc 0 M, ∫ t in (0 : ℝ)..1, deriv (fun s => ψ s (X t r)) t :=
      hFubini hψ.hContT (fun t ht x => (hBψ t ht x).2.2.2.1)
    have hESq : (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂μ_geo (clampUnitTime t)) =
        ∫ r in Ioc 0 M, ∫ t in (0 : ℝ)..1, (deriv (ψ t) (X t r)) ^ 2 :=
      hFubini (F := fun t x => (deriv (ψ t) x) ^ 2) (hψ.hCont1.pow 2)
        (fun t ht x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBψ t ht x).2.1 2)
    -- Pointwise rank inequality via FTC along `t ↦ ψ t (X t r)`!
    have hRankBound (r : ℝ) (hr : r ∈ Ioc 0 M) :
        ψ 1 (X 1 r) - ψ 0 (X 0 r) - (∫ t in (0 : ℝ)..1, deriv (fun s => ψ s (X t r)) t) -
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (deriv (ψ t) (X t r)) ^ 2) ≤ 2 * R_end ^ 2 := by
      let v : ℝ := H_δ r - G_δ r
      have hChain (t : ℝ) : HasDerivAt (fun s => ψ s (X s r))
          (deriv (fun s => ψ s (X t r)) t + v * deriv (ψ t) (X t r)) t := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hTimeD : HasDerivAt (fun s => ψ s (X t r)) (deriv (fun s => ψ s (X t r)) t) t :=
          ((hψ.hTimeCD (X t r)).differentiable (by norm_num) t).hasDerivAt
        have hLim2 : Tendsto (fun s => (s - t)⁻¹ * (ψ s (X t r) - ψ t (X t r))) (𝓝[≠] t)
            (𝓝 (deriv (fun s => ψ s (X t r)) t)) := by
          have hSlope : (fun s => (s - t)⁻¹ * (ψ s (X t r) - ψ t (X t r))) =
              slope (fun s => ψ s (X t r)) t := by
            funext s
            rw [slope_def_field, div_eq_inv_mul]
          rw [hSlope]
          exact hasDerivAt_iff_tendsto_slope.mp hTimeD
        have hSpaceSlope (s : ℝ) (hs : s ≠ t) :
            (s - t)⁻¹ * (ψ s (X s r) - ψ s (X t r)) =
              v * ∫ θ in (0 : ℝ)..1, deriv (ψ s) (X t r + θ * ((s - t) * v)) := by
          have hXDiff : X s r = X t r + (s - t) * v := by dsimp only [X, v]; ring
          have hFTC1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
            (f := fun θ => ψ s (X t r + θ * ((s - t) * v)))
            (f' := fun θ => ((s - t) * v) * deriv (ψ s) (X t r + θ * ((s - t) * v)))
            (fun θ _ => by
              have hLin : HasDerivAt (fun u => X t r + u * ((s - t) * v)) ((s - t) * v) θ := by
                simpa using ((hasDerivAt_id θ).mul_const ((s - t) * v)).const_add (X t r)
              have hSp := ((hψ.hSpaceCD s).differentiable (by norm_num) (X t r + θ * ((s - t) * v))).hasDerivAt
              simpa only [Function.comp_def, mul_comm] using! hSp.comp θ hLin)
            ((continuous_const.mul ((hψ.hCont1.comp (continuous_const.prodMk
              (continuous_const.add (continuous_id.mul continuous_const)))))).intervalIntegrable 0 1)
          simp only [one_mul, zero_mul, add_zero, ← hXDiff] at hFTC1
          rw [intervalIntegral.integral_const_mul] at hFTC1
          have hst : s - t ≠ 0 := sub_ne_zero.mpr hs
          rw [← hFTC1]; field_simp [hst]
        have hLim1 : Tendsto (fun s => (s - t)⁻¹ * (ψ s (X s r) - ψ s (X t r))) (𝓝[≠] t)
            (𝓝 (v * deriv (ψ t) (X t r))) := by
          have hContInt : Continuous (fun s : ℝ => v * ∫ θ in (0 : ℝ)..1, deriv (ψ s) (X t r + θ * ((s - t) * v))) := by
            refine continuous_const.mul ?_
            have hF : Continuous (fun p : ℝ × ℝ => deriv (ψ p.1) (X t r + p.2 * ((p.1 - t) * v))) :=
              hψ.hCont1.comp (continuous_fst.prodMk
                (continuous_const.add (continuous_snd.mul ((continuous_fst.sub continuous_const).mul continuous_const))))
            exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
          have hAtT : v * (∫ θ in (0 : ℝ)..1, deriv (ψ t) (X t r + θ * ((t - t) * v))) = v * deriv (ψ t) (X t r) := by
            simp only [sub_self, zero_mul, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
          have hT := hContInt.continuousAt.tendsto (x := t)
          rw [hAtT] at hT
          refine (hT.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hSpaceSlope s hs).symm
        have hSum := hLim2.add hLim1
        refine hSum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [slope_def_field, div_eq_inv_mul]; ring
      have hXContR : Continuous (fun t : ℝ => X t r) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
      have hC_t : Continuous (fun t : ℝ => deriv (fun s => ψ s (X t r)) t) :=
        hψ.hContT.comp (continuous_id.prodMk hXContR)
      have hC_x : Continuous (fun t : ℝ => deriv (ψ t) (X t r)) :=
        hψ.hCont1.comp (continuous_id.prodMk hXContR)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun t _ => hChain t) ((hC_t.add (continuous_const.mul hC_x)).intervalIntegrable 0 1)
      have hVC : Continuous (fun t => v * deriv (ψ t) (X t r)) :=
        continuous_const.mul hC_x
      rw [← hFTC]
      erw [intervalIntegral.integral_add (μ := volume)
        (hC_t.intervalIntegrable 0 1) (hVC.intervalIntegrable 0 1)]
      rw [← intervalIntegral.integral_const_mul,
        show (∫ t in (0 : ℝ)..1, deriv (fun s => ψ s (X t r)) t) +
            (∫ t in (0 : ℝ)..1, v * deriv (ψ t) (X t r)) -
            (∫ t in (0 : ℝ)..1, deriv (fun s => ψ s (X t r)) t) -
            (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * (deriv (ψ t) (X t r)) ^ 2) =
          (∫ t in (0 : ℝ)..1, v * deriv (ψ t) (X t r)) -
            (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * (deriv (ψ t) (X t r)) ^ 2) by ring]
      have hHalfSqC : Continuous (fun t => (1 / 2 : ℝ) * (deriv (ψ t) (X t r)) ^ 2) :=
        continuous_const.mul (hC_x.pow 2)
      erw [← intervalIntegral.integral_sub (μ := volume)
        (hVC.intervalIntegrable 0 1) (hHalfSqC.intervalIntegrable 0 1)]
      have hvBnd : (1 / 2 : ℝ) * v ^ 2 ≤ 2 * R_end ^ 2 := by
        have hGr : |G_δ r| ≤ R_end := abs_le.mpr (by simpa [X] using hXRange 0 ⟨le_rfl, zero_le_one⟩ r (Ioc_subset_Icc_self hr))
        have hHr : |H_δ r| ≤ R_end := abs_le.mpr (by simpa [X] using hXRange 1 ⟨zero_le_one, le_rfl⟩ r (Ioc_subset_Icc_self hr))
        have hvAbs : |v| ≤ 2 * R_end := (abs_sub _ _).trans (by linarith)
        have hvSq : v ^ 2 ≤ (2 * R_end) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvAbs 2
        linarith only [hvSq]
      calc (∫ t in (0 : ℝ)..1, (v * deriv (ψ t) (X t r) - (1 / 2 : ℝ) * (deriv (ψ t) (X t r)) ^ 2))
          ≤ ∫ _ in (0 : ℝ)..1, ((1 / 2 : ℝ) * v ^ 2) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((continuous_const.mul hC_x).sub (continuous_const.mul (hC_x.pow 2))).intervalIntegrable 0 1)
              intervalIntegrable_const fun t _ => ?_
            nlinarith [sq_nonneg (deriv (ψ t) (X t r) - v)]
        _ = (1 / 2 : ℝ) * v ^ 2 := by simp
        _ ≤ 2 * R_end ^ 2 := hvBnd
    -- Integrate `hRankBound` over `r ∈ Ioc 0 M`!
    have hIntOnBnd {g : ℝ → ℝ} (hg : ContinuousOn g (Ioc 0 M)) {Bg : ℝ}
        (hBg : ∀ r ∈ Ioc 0 M, |g r| ≤ Bg) : IntegrableOn g (Ioc 0 M) volume :=
      (integrableOn_const (C := max Bg 0) (s := Ioc 0 M) (hs := measure_Ioc_lt_top.ne)).mono'
        (hg.aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
          rw [Real.norm_eq_abs]; exact (hBg r hr).trans (le_max_left _ 0))
    have hI1 : IntegrableOn (fun r => ψ 1 (X 1 r)) (Ioc 0 M) volume :=
      hIntOnBnd ((hψ.hCont0.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
        ((hXContOn 1).mono Ioc_subset_Icc_self)) (fun r _ => (hBψ 1 ⟨zero_le_one, le_rfl⟩ _).1)
    have hI0 : IntegrableOn (fun r => ψ 0 (X 0 r)) (Ioc 0 M) volume :=
      hIntOnBnd ((hψ.hCont0.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
        ((hXContOn 0).mono Ioc_subset_Icc_self)) (fun r _ => (hBψ 0 ⟨le_rfl, zero_le_one⟩ _).1)
    have hContParam {F : ℝ → ℝ → ℝ} (hFC : Continuous (Function.uncurry F)) :
        ContinuousOn (fun r => ∫ t in (0 : ℝ)..1, F t (X t r)) (Ioc 0 M) := by
      have hXCl : Continuous (fun p : ℝ × ℝ => (p.2, (1 - p.2) * G_δ (max 0 (min p.1 M)) + p.2 * H_δ (max 0 (min p.1 M)))) := by
        have hClamp : Continuous (fun r : ℝ => max 0 (min r M)) := continuous_const.max (continuous_id.min continuous_const)
        have hGm : Continuous (fun r : ℝ => G_δ (max 0 (min r M))) :=
          hGδ.1.comp_continuous hClamp fun r => ⟨le_max_left _ _, max_le hM0.le (min_le_right _ _)⟩
        have hHm : Continuous (fun r : ℝ => H_δ (max 0 (min r M))) :=
          hHδ.1.comp_continuous hClamp fun r => ⟨le_max_left _ _, max_le hM0.le (min_le_right _ _)⟩
        exact continuous_snd.prodMk
          (((continuous_const.sub continuous_snd).mul (hGm.comp continuous_fst)).add
            (continuous_snd.mul (hHm.comp continuous_fst)))
      have hFCX : Continuous (Function.uncurry (fun r t : ℝ =>
          F t ((1 - t) * G_δ (max 0 (min r M)) + t * H_δ (max 0 (min r M))))) :=
        hFC.comp hXCl
      have hC := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hFCX 0 1
      refine hC.continuousOn.congr fun r hr => ?_
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [X]; rw [min_eq_left hr.2, max_eq_right hr.1.le]
    have hIT : IntegrableOn (fun r => ∫ t in (0 : ℝ)..1, deriv (fun s => ψ s (X t r)) t) (Ioc 0 M) volume :=
      hIntOnBnd (hContParam (F := fun t x => deriv (fun s => ψ s x) t) hψ.hContT) fun r _ => by
        calc |∫ t in (0 : ℝ)..1, deriv (fun s => ψ s (X t r)) t|
            ≤ ∫ t in (0 : ℝ)..1, |deriv (fun s => ψ s (X t r)) t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, Bψ := intervalIntegral.integral_mono_on zero_le_one
              ((hψ.hContT.comp (continuous_id.prodMk (((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const)))).abs.intervalIntegrable 0 1)
              intervalIntegrable_const fun t ht => (hBψ t ht _).2.2.2.1
          _ = Bψ := by simp
    have hISq : IntegrableOn (fun r => ∫ t in (0 : ℝ)..1, (deriv (ψ t) (X t r)) ^ 2) (Ioc 0 M) volume :=
      hIntOnBnd (hContParam (F := fun t x => (deriv (ψ t) x) ^ 2) (hψ.hCont1.pow 2)) fun r _ => by
        calc |∫ t in (0 : ℝ)..1, (deriv (ψ t) (X t r)) ^ 2|
            ≤ ∫ t in (0 : ℝ)..1, |(deriv (ψ t) (X t r)) ^ 2| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, Bψ ^ 2 := intervalIntegral.integral_mono_on zero_le_one
              (((hψ.hCont1.pow 2).comp (continuous_id.prodMk (((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const)))).abs.intervalIntegrable 0 1)
              intervalIntegrable_const fun t ht => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBψ t ht _).2.1 2
          _ = Bψ ^ 2 := by simp
    unfold benamouBrenierDual
    have hI10 : IntegrableOn (fun r => ψ 1 (X 1 r) - ψ 0 (X 0 r)) (Ioc 0 M) volume := hI1.sub hI0
    have hI10T : IntegrableOn (fun r => (ψ 1 (X 1 r) - ψ 0 (X 0 r)) -
        ∫ t in (0 : ℝ)..1, deriv (fun s => ψ s (X t r)) t) (Ioc 0 M) volume := hI10.sub hIT
    have hISqH : IntegrableOn (fun r => (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (deriv (ψ t) (X t r)) ^ 2)
        (Ioc 0 M) volume := hISq.const_mul (1 / 2)
    rw [hE1, hE0, hET, hESq, ← integral_const_mul,
      ← integral_sub hI1 hI0, ← integral_sub hI10 hIT, ← integral_sub hI10T hISqH]
    calc (∫ r in Ioc 0 M, _)
        ≤ ∫ _ in Ioc 0 M, (2 * R_end ^ 2) :=
          setIntegral_mono_on (hI10T.sub hISqH)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hRankBound
      _ = 2 * M * R_end ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hM0.le]; ring
  exact ⟨μ_geo, hReg, hCubeInt, hBB⟩

private theorem regularLimit_midpoint_props {L K₁ K₂ : ℝ} {G H : ℝ → ℝ}
    {ν₁ ν₂ : UnitTime → Measure ℝ} (hL : 1 ≤ L)
    (hReg₁ : TallBridgeRegularLimit L G H ν₁) (hReg₂ : TallBridgeRegularLimit L G H ν₂)
    (hCube₁ : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν₁ p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hCube₂ : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν₂ p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hK₁ : ∀ ψ, SmoothCompactTest ψ → benamouBrenierDual ν₁ ψ ≤ K₁)
    (hK₂ : ∀ ψ, SmoothCompactTest ψ → benamouBrenierDual ν₂ ψ ≤ K₂) :
    let ν_mid : UnitTime → Measure ℝ := fun t => ENNReal.ofReal (1 / 2) • ν₁ t + ENNReal.ofReal (1 / 2) • ν₂ t
    TallBridgeRegularLimit L G H ν_mid ∧
    ((fun p : ℝ × ℝ => regularLimitDensity ν_mid p.1 p.2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun p : ℝ × ℝ => (regularLimitDensity ν₁ p.1 p.2 + regularLimitDensity ν₂ p.1 p.2) / 2) ∧
    Integrable (fun p : ℝ × ℝ => ((regularLimitDensity ν₁ p.1 p.2 + regularLimitDensity ν₂ p.1 p.2) / 2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
    Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν_mid p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
    (∀ ψ, SmoothCompactTest ψ → benamouBrenierDual ν_mid ψ ≤ (K₁ + K₂) / 2) := by
  intro ν_mid
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hMidTotal (t : UnitTime) : ν_mid t univ = ENNReal.ofReal M := by
    dsimp only [ν_mid]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      hReg₁.total t, hReg₂.total t, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
    rfl
  have hMidReal (t : UnitTime) (s : Set ℝ) :
      (ν_mid t).real s = (1 / 2 : ℝ) * (ν₁ t).real s + (1 / 2 : ℝ) * (ν₂ t).real s := by
    haveI : IsFiniteMeasure (ν₁ t) := ⟨by rw [hReg₁.total]; exact ENNReal.ofReal_lt_top⟩
    haveI : IsFiniteMeasure (ν₂ t) := ⟨by rw [hReg₂.total]; exact ENNReal.ofReal_lt_top⟩
    dsimp only [ν_mid]
    rw [measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    rfl
  have hMidInt {f : ℝ → ℝ} (t : UnitTime) (hf1 : Integrable f (ν₁ t)) (hf2 : Integrable f (ν₂ t)) :
      (∫ x, f x ∂ν_mid t) = (1 / 2 : ℝ) * (∫ x, f x ∂ν₁ t) + (1 / 2 : ℝ) * (∫ x, f x ∂ν₂ t) := by
    dsimp only [ν_mid]
    rw [integral_add_measure (hf1.smul_measure ENNReal.ofReal_ne_top) (hf2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  have hHalfAdd (μ : Measure ℝ) : ENNReal.ofReal (1 / 2) • μ + ENNReal.ofReal (1 / 2) • μ = μ := by
    ext s _
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hMidWD {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
      (hfM : AEMeasurable f volume) (hgM : AEMeasurable g volume) :
      ENNReal.ofReal (1 / 2) • volume.withDensity (fun x => ENNReal.ofReal (f x)) +
      ENNReal.ofReal (1 / 2) • volume.withDensity (fun x => ENNReal.ofReal (g x)) =
        volume.withDensity (fun x => ENNReal.ofReal ((f x + g x) / 2)) := by
    ext s hs
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul'' _ hfM.ennreal_ofReal.restrict,
      ← lintegral_const_mul'' _ hgM.ennreal_ofReal.restrict,
      ← lintegral_add_left' (hfM.ennreal_ofReal.const_mul _).restrict]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hf x)) (mul_nonneg (by norm_num) (hg x))]
    congr 1; ring
  have hMidReg : TallBridgeRegularLimit L G H ν_mid := by
    obtain ⟨R₁, hR₁Pos, hSupp₁⟩ := hReg₁.compactSupport
    obtain ⟨R₂, hR₂Pos, hSupp₂⟩ := hReg₂.compactSupport
    obtain ⟨C₁, hC₁Pos, hHold₁⟩ := hReg₁.holder
    obtain ⟨C₂, hC₂Pos, hHold₂⟩ := hReg₂.holder
    refine ⟨hMidTotal, by dsimp only [ν_mid]; rw [hReg₁.start, hReg₂.start, hHalfAdd],
      by dsimp only [ν_mid]; rw [hReg₁.finish, hReg₂.finish, hHalfAdd], ?_, ?_, ?_, ?_⟩
    · intro f
      have hEq (t : UnitTime) : (∫ z, f z ∂ν_mid t) =
          (1 / 2 : ℝ) * (∫ z, f z ∂ν₁ t) + (1 / 2 : ℝ) * (∫ z, f z ∂ν₂ t) := by
        haveI : IsFiniteMeasure (ν₁ t) := ⟨by rw [hReg₁.total]; exact ENNReal.ofReal_lt_top⟩
        haveI : IsFiniteMeasure (ν₂ t) := ⟨by rw [hReg₂.total]; exact ENNReal.ofReal_lt_top⟩
        exact hMidInt t (f.integrable _) (f.integrable _)
      simp_rw [hEq]
      exact (continuous_const.mul (hReg₁.continuous f)).add (continuous_const.mul (hReg₂.continuous f))
    · refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁Pos (le_max_left _ _), fun t => ?_⟩
      dsimp only [ν_mid]
      have hSub1 : (Icc (-max R₁ R₂) (max R₁ R₂))ᶜ ⊆ (Icc (-R₁) R₁)ᶜ := fun x hx hIn =>
        hx ⟨by linarith [hIn.1, le_max_left R₁ R₂], hIn.2.trans (le_max_left _ _)⟩
      have hSub2 : (Icc (-max R₁ R₂) (max R₁ R₂))ᶜ ⊆ (Icc (-R₂) R₂)ᶜ := fun x hx hIn =>
        hx ⟨by linarith [hIn.1, le_max_right R₁ R₂], hIn.2.trans (le_max_right _ _)⟩
      simp only [Measure.add_apply, Measure.smul_apply,
        measure_mono_null hSub1 (hSupp₁ t), measure_mono_null hSub2 (hSupp₂ t), smul_zero, add_zero]
    · refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁Pos (le_max_left _ _), fun s t z => ?_⟩
      haveI : IsFiniteMeasure (ν₁ t) := ⟨by rw [hReg₁.total]; exact ENNReal.ofReal_lt_top⟩
      haveI : IsFiniteMeasure (ν₂ t) := ⟨by rw [hReg₂.total]; exact ENNReal.ofReal_lt_top⟩
      have hA1 : Antitone (fun w => (ν₁ t).real (Ici w)) := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
      have hA2 : Antitone (fun w => (ν₂ t).real (Ici w)) := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
      have hH1 := (hHold₁ s t).mono hA1 (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg (abs_nonneg _) _)) z
      have hH2 := (hHold₂ s t).mono hA2 (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg (abs_nonneg _) _)) z
      dsimp only
      rw [hMidReal s, hMidReal t, hMidReal t]
      exact ⟨by linarith only [hH1.1, hH2.1], by linarith only [hH1.2, hH2.2]⟩
    · intro δ_i hδi
      obtain ⟨C₁, hC₁Pos, hD₁⟩ := hReg₁.interiorDensity δ_i hδi
      obtain ⟨C₂, hC₂Pos, hD₂⟩ := hReg₂.interiorDensity δ_i hδi
      refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁Pos (le_max_left _ _), fun t ht1 ht2 => ?_⟩
      obtain ⟨f₁, hf₁Int, hf₁WD, hf₁Bnd⟩ := hD₁ t ht1 ht2
      obtain ⟨f₂, hf₂Int, hf₂WD, hf₂Bnd⟩ := hD₂ t ht1 ht2
      refine ⟨fun x => (f₁ x + f₂ x) / 2, (hf₁Int.add hf₂Int).div_const 2, ?_, fun x => ?_⟩
      · dsimp only [ν_mid]; rw [hf₁WD, hf₂WD]
        exact hMidWD (fun y => (hf₁Bnd y).1) (fun y => (hf₂Bnd y).1) hf₁Int.aemeasurable hf₂Int.aemeasurable
      · exact ⟨by linarith [(hf₁Bnd x).1, (hf₂Bnd x).1],
          by linarith [(hf₁Bnd x).2, (hf₂Bnd x).2, le_max_left C₁ C₂, le_max_right C₁ C₂]⟩
  obtain ⟨hρ1M, hρ1NN, _, _, hρ1WD⟩ := regularLimitDensity_props hL hReg₁
  obtain ⟨hρ2M, hρ2NN, _, _, hρ2WD⟩ := regularLimitDensity_props hL hReg₂
  obtain ⟨hρmM, hρmNN, _, _, hρmWD⟩ := regularLimitDensity_props hL hMidReg
  have hMidSliceAE (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      regularLimitDensity ν_mid t =ᵐ[volume] fun x => (regularLimitDensity ν₁ t x + regularLimitDensity ν₂ t x) / 2 := by
    have hWD1 : ν_mid (clampUnitTime t) = volume.withDensity (fun x => ENNReal.ofReal (regularLimitDensity ν_mid t x)) :=
      (hρmWD t ht).2
    have hWD2 : ν_mid (clampUnitTime t) =
        volume.withDensity (fun x => ENNReal.ofReal ((regularLimitDensity ν₁ t x + regularLimitDensity ν₂ t x) / 2)) := by
      dsimp only [ν_mid]; rw [(hρ1WD t ht).2, (hρ2WD t ht).2]
      exact hMidWD (hρ1NN t) (hρ2NN t) (hρ1WD t ht).1.aemeasurable (hρ2WD t ht).1.aemeasurable
    have hAE := (withDensity_eq_iff_of_sigmaFinite
      (hρmWD t ht).1.aemeasurable.ennreal_ofReal
      (((hρ1WD t ht).1.add (hρ2WD t ht).1).div_const 2).aemeasurable.ennreal_ofReal).mp (hWD1.symm.trans hWD2)
    exact hAE.mono fun x hx => (ENNReal.ofReal_eq_ofReal_iff (hρmNN t x)
      (by linarith [hρ1NN t x, hρ2NN t x])).mp hx
  have hMidProdAE : (fun p : ℝ × ℝ => regularLimitDensity ν_mid p.1 p.2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun p : ℝ × ℝ => (regularLimitDensity ν₁ p.1 p.2 + regularLimitDensity ν₂ p.1 p.2) / 2 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hMeasEq : MeasurableSet {p : ℝ × ℝ | regularLimitDensity ν_mid p.1 p.2 =
        (regularLimitDensity ν₁ p.1 p.2 + regularLimitDensity ν₂ p.1 p.2) / 2} :=
      measurableSet_eq_fun hρmM ((hρ1M.add hρ2M).div_const 2)
    change ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod volume),
      regularLimitDensity ν_mid p.1 p.2 = (regularLimitDensity ν₁ p.1 p.2 + regularLimitDensity ν₂ p.1 p.2) / 2
    rw [Measure.ae_prod_iff_ae_ae hMeasEq]
    exact (ae_restrict_mem measurableSet_Ioo).mono hMidSliceAE
  have hCubeMidAvg : Integrable (fun p : ℝ × ℝ => ((regularLimitDensity ν₁ p.1 p.2 + regularLimitDensity ν₂ p.1 p.2) / 2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    refine ((hCube₁.const_mul (1 / 2)).add (hCube₂.const_mul (1 / 2))).mono'
      (((hρ1M.add hρ2M).div_const 2).pow_const 3).aestronglyMeasurable (ae_of_all _ fun ⟨t, x⟩ => ?_)
    have h1 := hρ1NN t x; have h2 := hρ2NN t x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) 3)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (regularLimitDensity ν₁ t x - regularLimitDensity ν₂ t x)]
  have hCubeMid : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν_mid p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    hCubeMidAvg.congr (hMidProdAE.symm.mono fun p hp => by dsimp only at hp ⊢; rw [hp])
  have hMidBB : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν_mid ψ ≤ (K₁ + K₂) / 2 := by
    intro ψ hψ
    obtain ⟨Bψ, _, hBψ⟩ := hψ.uniform_bounds
    have hIntU {g : ℝ → ℝ} (hgC : Continuous g) {Bg : ℝ} (hBg : ∀ x, |g x| ≤ Bg) (u : UnitTime) :
        Integrable g (ν₁ u) ∧ Integrable g (ν₂ u) := by
      haveI : IsFiniteMeasure (ν₁ u) := ⟨by rw [hReg₁.total]; exact ENNReal.ofReal_lt_top⟩
      haveI : IsFiniteMeasure (ν₂ u) := ⟨by rw [hReg₂.total]; exact ENNReal.ofReal_lt_top⟩
      exact ⟨(integrable_const (max Bg 0)).mono' hgC.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hBg x).trans (le_max_left _ 0)),
        (integrable_const (max Bg 0)).mono' hgC.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hBg x).trans (le_max_left _ 0))⟩
    have hE1 : (∫ x, ψ 1 x ∂ν_mid unitTimeOne) =
        (1 / 2 : ℝ) * (∫ x, ψ 1 x ∂ν₁ unitTimeOne) + (1 / 2 : ℝ) * (∫ x, ψ 1 x ∂ν₂ unitTimeOne) :=
      hMidInt unitTimeOne
        (hIntU (g := ψ 1) (hψ.hCont0.comp (continuous_const.prodMk continuous_id)) (fun x => (hBψ 1 ⟨zero_le_one, le_rfl⟩ x).1) unitTimeOne).1
        (hIntU (g := ψ 1) (hψ.hCont0.comp (continuous_const.prodMk continuous_id)) (fun x => (hBψ 1 ⟨zero_le_one, le_rfl⟩ x).1) unitTimeOne).2
    have hE0 : (∫ x, ψ 0 x ∂ν_mid unitTimeZero) =
        (1 / 2 : ℝ) * (∫ x, ψ 0 x ∂ν₁ unitTimeZero) + (1 / 2 : ℝ) * (∫ x, ψ 0 x ∂ν₂ unitTimeZero) :=
      hMidInt unitTimeZero
        (hIntU (g := ψ 0) (hψ.hCont0.comp (continuous_const.prodMk continuous_id)) (fun x => (hBψ 0 ⟨le_rfl, zero_le_one⟩ x).1) unitTimeZero).1
        (hIntU (g := ψ 0) (hψ.hCont0.comp (continuous_const.prodMk continuous_id)) (fun x => (hBψ 0 ⟨le_rfl, zero_le_one⟩ x).1) unitTimeZero).2
    have hET : (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν_mid (clampUnitTime t)) =
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν₁ (clampUnitTime t)) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν₂ (clampUnitTime t)) := by
      have hC1 := continuous_integral_of_regularLimit hL hReg₁ (F := fun t x => deriv (fun s => ψ s x) t) hψ.hContT
      have hC2 := continuous_integral_of_regularLimit hL hReg₂ (F := fun t x => deriv (fun s => ψ s x) t) hψ.hContT
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hC1.intervalIntegrable 0 1).const_mul _) ((hC2.intervalIntegrable 0 1).const_mul _)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have hI := hIntU (hψ.hContT.comp (continuous_const.prodMk continuous_id))
        (fun x => (hBψ t ht x).2.2.2.1) (clampUnitTime t)
      exact hMidInt (clampUnitTime t) hI.1 hI.2
    have hESq : (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν_mid (clampUnitTime t)) =
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν₁ (clampUnitTime t)) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν₂ (clampUnitTime t)) := by
      have hSq : Continuous (Function.uncurry (fun t x => (deriv (ψ t) x) ^ 2)) := by
        simpa only [Function.uncurry, Pi.pow_def] using! hψ.hCont1.pow 2
      have hC1 := continuous_integral_of_regularLimit hL hReg₁ hSq
      have hC2 := continuous_integral_of_regularLimit hL hReg₂ hSq
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hC1.intervalIntegrable 0 1).const_mul _) ((hC2.intervalIntegrable 0 1).const_mul _)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have hSqSlice : Continuous (fun x => (deriv (ψ t) x) ^ 2) :=
        hSq.comp (continuous_const.prodMk continuous_id)
      have hI := hIntU hSqSlice
        (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBψ t ht x).2.1 2)
        (clampUnitTime t)
      exact hMidInt (clampUnitTime t) hI.1 hI.2
    have hEqMid : benamouBrenierDual ν_mid ψ = (1 / 2 : ℝ) * benamouBrenierDual ν₁ ψ + (1 / 2 : ℝ) * benamouBrenierDual ν₂ ψ := by
      unfold benamouBrenierDual; rw [hE1, hE0, hET, hESq]; ring
    linarith only [hEqMid, hK₁ ψ hψ, hK₂ ψ hψ]
  exact ⟨hMidReg, hMidProdAE, hCubeMidAvg, hCubeMid, hMidBB⟩

private theorem regularLimit_eq_of_density_ae {L : ℝ} {G H : ℝ → ℝ}
    {ν₁ ν₂ : UnitTime → Measure ℝ} (hL : 1 ≤ L)
    (hReg₁ : TallBridgeRegularLimit L G H ν₁) (hReg₂ : TallBridgeRegularLimit L G H ν₂)
    (hProdAE : (fun p : ℝ × ℝ => regularLimitDensity ν₁ p.1 p.2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun p : ℝ × ℝ => regularLimitDensity ν₂ p.1 p.2) :
    ν₁ = ν₂ := by
  obtain ⟨hρ1M, _, _, _, hρ1WD⟩ := regularLimitDensity_props hL hReg₁
  obtain ⟨hρ2M, _, _, _, hρ2WD⟩ := regularLimitDensity_props hL hReg₂
  have hTimeAE : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      regularLimitDensity ν₁ t =ᵐ[volume] regularLimitDensity ν₂ t := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hProdAE
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hρ1M hρ2M)).mp hProdAE
  have hEqAE : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ν₁ (clampUnitTime t) = ν₂ (clampUnitTime t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hTimeAE] with t ht hSlice
    rw [(hρ1WD t ht).2, (hρ2WD t ht).2]
    exact withDensity_congr_ae (hSlice.mono fun x hx => congrArg ENNReal.ofReal hx)
  obtain ⟨C₁, hC₁Pos, hHold₁⟩ := hReg₁.holder
  obtain ⟨C₂, hC₂Pos, hHold₂⟩ := hReg₂.holder
  funext t₀
  refine measure_eq_of_tallTailApprox (by rw [hReg₁.total]; exact ENNReal.ofReal_ne_top)
    (by rw [hReg₂.total]; exact ENNReal.ofReal_ne_top) fun ε hε => ?_
  let r_t : ℝ := min (1 / 2) ((ε / (C₁ + C₂ + 1)) ^ (3 : ℝ))
  have hrtPos : 0 < r_t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let a_i : ℝ := max 0 ((t₀ : ℝ) - r_t)
  let b_i : ℝ := min 1 ((t₀ : ℝ) + r_t)
  have hab : a_i < b_i := by
    dsimp only [a_i, b_i]
    exact max_lt (lt_min zero_lt_one (by linarith [t₀.property.1]))
      (lt_min (by linarith [t₀.property.2]) (by linarith))
  have hSubIoo : Ioo a_i b_i ⊆ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨(le_max_left 0 _).trans_lt ht.1, ht.2.trans_le (min_le_left 1 _)⟩
  have hPosVol : 0 < (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo a_i b_i) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hSubIoo, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hExT : ∃ t ∈ Ioo a_i b_i, ν₁ (clampUnitTime t) = ν₂ (clampUnitTime t) := by
    by_contra hNone
    push_neg at hNone
    have hNull : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo a_i b_i) = 0 :=
      measure_mono_null (fun t ht => hNone t ht) (ae_iff.mp hEqAE)
    exact hPosVol.ne' hNull
  obtain ⟨t, htMem, htEq⟩ := hExT
  have ht01 : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hSubIoo htMem)
  have hDist : |(clampUnitTime t : ℝ) - (t₀ : ℝ)| < r_t := by
    rw [clampUnitTime_eq ht01, abs_lt]
    have h1 : (t₀ : ℝ) - r_t < t := (le_max_right 0 _).trans_lt htMem.1
    have h2 : t < (t₀ : ℝ) + r_t := htMem.2.trans_le (min_le_right 1 _)
    exact ⟨by linarith, by linarith⟩
  have hPowLt : |(clampUnitTime t : ℝ) - (t₀ : ℝ)| ^ (1 / 3 : ℝ) ≤ ε / (C₁ + C₂ + 1) := by
    have h1 : |(clampUnitTime t : ℝ) - (t₀ : ℝ)| ≤ (ε / (C₁ + C₂ + 1)) ^ (3 : ℝ) :=
      hDist.le.trans (min_le_right _ _)
    have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
  have hStep1 := hHold₁ t₀ (clampUnitTime t)
  have hStep2 := hHold₂ (clampUnitTime t) t₀
  rw [htEq] at hStep1
  have hChain := hStep1.trans hStep2
  haveI : IsFiniteMeasure (ν₂ t₀) := ⟨by rw [hReg₂.total]; exact ENNReal.ofReal_lt_top⟩
  refine hChain.mono (fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)) ?_
  rw [abs_sub_comm (t₀ : ℝ) (clampUnitTime t : ℝ)]
  have hSum : (C₁ + C₂) * |(clampUnitTime t : ℝ) - (t₀ : ℝ)| ^ (1 / 3 : ℝ) ≤ ε := by
    have hFrac : (C₁ + C₂) / (C₁ + C₂ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc (C₁ + C₂) * |(clampUnitTime t : ℝ) - (t₀ : ℝ)| ^ (1 / 3 : ℝ)
        ≤ (C₁ + C₂) * (ε / (C₁ + C₂ + 1)) := mul_le_mul_of_nonneg_left hPowLt (by positivity)
      _ = ((C₁ + C₂) / (C₁ + C₂ + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hFrac hε.le
      _ = ε := one_mul _
  linarith only [hSum]

/-- **Variational Upper Bound from Any Regular Competitor**:
For strict-slope endpoints `(G_δ, H_δ)`, any regular subsequential limit `ν` has dual
Matytsin action bounded above by the action of any regular competitor `ν_comp` sharing the
same endpoints. -/
theorem strictSlope_upper_from_competitor {L U δ K : ℝ} {G H : ℝ → ℝ}
    {ρ₀ ρ₁ : ℝ → ℝ} {ν_comp ν : UnitTime → Measure ℝ} {kSeq : ℕ → ℕ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H)
    (hρ₀M : Measurable ρ₀) (hρ₁M : Measurable ρ₁)
    (hρ₀Int : Integrable ρ₀ volume) (hρ₁Int : Integrable ρ₁ volume)
    (hρ₀WD : tallRankProfileMeasure (strictSlopeProfile δ G) (L ^ (3 / 2 : ℝ)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)))
    (hρ₁WD : tallRankProfileMeasure (strictSlopeProfile δ H) (L ^ (3 / 2 : ℝ)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hρ₀Bnd : ∀ x, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ 1 / δ) (hρ₁Bnd : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ 1 / δ)
    (hρ₀Supp : ∀ x, (U + 2 * δ * L ^ (1 / 2 : ℝ)) * L + (U + 2 * δ * L ^ (1 / 2 : ℝ)) + 1 < |x| → ρ₀ x = 0)
    (hρ₁Supp : ∀ x, (U + 2 * δ * L ^ (1 / 2 : ℝ)) * L + (U + 2 * δ * L ^ (1 / 2 : ℝ)) + 1 < |x| → ρ₁ x = 0)
    (hkMono : StrictMono kSeq)
    (hkExact : ∀ j, ∃ n, kSeq j ≤ n ∧ (n : ℝ) = L ^ (3 / 2 : ℝ) * (kSeq j : ℝ))
    (hRegC : TallBridgeRegularLimit L (strictSlopeProfile δ G) (strictSlopeProfile δ H) ν_comp)
    (hCubeC : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν_comp p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hBBC : ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ → benamouBrenierDual ν_comp ψ ≤ K)
    (hReg : TallBridgeRegularLimit L (strictSlopeProfile δ G) (strictSlopeProfile δ H) ν)
    (hSubConv : TallSubseqConverges L (strictSlopeProfile δ G) (strictSlopeProfile δ H) kSeq ν) :
    ∀ φ : ℝ → ℝ → ℝ, SmoothCompactTest φ →
      matytsinDualJ ν φ ≤
        K + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_comp t x) ^ 3) +
        logEnergy ρ₁ - logEnergy ρ₀ := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  let U' : ℝ := U + 2 * δ * L ^ (1 / 2 : ℝ)
  let R_end : ℝ := U' * L + U' + 1
  have hU'0 : 0 ≤ U' := by dsimp only [U']; positivity
  have hRendPos : 0 < R_end := by dsimp only [R_end]; positivity
  have hGδ := tallRectangleEndpointProfile_strictSlope hL hU hδ hG
  have hHδ := tallRectangleEndpointProfile_strictSlope hL hU hδ hH
  have hTail₀Eq : (fun z => ∫ x in Ici z, ρ₀ x) = fun z => (tallRankProfileMeasure (strictSlopeProfile δ G) M).real (Ici z) := by
    funext z; rw [hρ₀WD, measureReal_def, withDensity_apply _ measurableSet_Ici,
      ← ofReal_integral_eq_lintegral_ofReal hρ₀Int.integrableOn (ae_of_all _ fun x => (hρ₀Bnd x).1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => (hρ₀Bnd x).1)]
  have hTail₁Eq : (fun z => ∫ x in Ici z, ρ₁ x) = fun z => (tallRankProfileMeasure (strictSlopeProfile δ H) M).real (Ici z) := by
    funext z; rw [hρ₁WD, measureReal_def, withDensity_apply _ measurableSet_Ici,
      ← ofReal_integral_eq_lintegral_ofReal hρ₁Int.integrableOn (ae_of_all _ fun x => (hρ₁Bnd x).1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => (hρ₁Bnd x).1)]
  obtain ⟨R_c, _, _, hApprox⟩ := exists_smoothHydroFlow_approx hL hRegC
    (by positivity : 0 ≤ 1 / δ) hRendPos.le hρ₀M hρ₁M
    (by rw [hRegC.start]; exact hρ₀WD) (by rw [hRegC.finish]; exact hρ₁WD)
    hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hCubeC hBBC
  intro φ hφ
  by_contra! hBad
  let S_c : ℝ := K + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_comp t x) ^ 3) +
    logEnergy ρ₁ - logEnergy ρ₀
  let ε : ℝ := (matytsinDualJ ν φ - S_c) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hBad) (by norm_num)
  obtain ⟨δ_end, hδendPos, hDualLe⟩ := matytsinDualJ_le_dysonFlowAction hL hU'0 hGδ hHδ
    hkMono hkExact hReg hSubConv hφ hε (le_max_right R_c R_end)
  obtain ⟨flow, hF0, hF1, hActLe⟩ := hApprox hε hδendPos
  have hF0' : TallTailApprox δ_end (fun z => ∫ x in Ici z, flow.ρ 0 x)
      (fun z => (ν unitTimeZero).real (Ici z)) := by
    rw [hReg.start, ← hTail₀Eq]; exact hF0
  have hF1' : TallTailApprox δ_end (fun z => ∫ x in Ici z, flow.ρ 1 x)
      (fun z => (ν unitTimeOne).real (Ici z)) := by
    rw [hReg.finish, ← hTail₁Eq]; exact hF1
  have hLe := hDualLe (flow.enlargeRadius (le_max_left R_c R_end)) hF0' hF1'
  change matytsinDualJ ν φ ≤ dysonFlowAction flow + ε at hLe
  have h3 : 3 * ε = matytsinDualJ ν φ - S_c := by dsimp only [ε]; ring
  dsimp only [S_c] at h3
  linarith only [hLe, hActLe, hε, h3]

private theorem iter_integral_eq_prod_Ioo {F : ℝ → ℝ → ℝ}
    (hInt : Integrable (fun p : ℝ × ℝ => F p.1 p.2) (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) :
    (∫ t in (0 : ℝ)..1, ∫ x : ℝ, F t x) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), F p.1 p.2 := by
  have hP : Integrable (fun p : ℝ × ℝ => F p.1 p.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hInt
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ hP, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma csSup_add_le_of_forall {S : Set ℝ} (hNe : S.Nonempty) {c rhs : ℝ}
    (h : ∀ x ∈ S, x + c ≤ rhs) : sSup S + c ≤ rhs := by
  have h1 : sSup S ≤ rhs - c := csSup_le hNe fun x hx => by linarith only [h x hx]
  linarith only [h1]

private lemma cube_avg_le_of_sup_bounds {K₁ K₂ I₁ I₂ I_mid C : ℝ}
    (h1 : K₁ + ((Real.pi ^ 2 / 6) * I₁ + C) ≤ (K₁ + K₂) / 2 + (Real.pi ^ 2 / 6) * I_mid + C)
    (h2 : K₂ + ((Real.pi ^ 2 / 6) * I₂ + C) ≤ (K₁ + K₂) / 2 + (Real.pi ^ 2 / 6) * I_mid + C) :
    (1 / 2 : ℝ) * I₁ + (1 / 2 : ℝ) * I₂ ≤ I_mid := by
  have hPiPos : 0 < Real.pi ^ 2 / 6 := by positivity
  have hMul : (Real.pi ^ 2 / 6) * ((1 / 2 : ℝ) * I₁ + (1 / 2 : ℝ) * I₂) ≤
      (Real.pi ^ 2 / 6) * I_mid := by
    linarith only [h1, h2]
  exact le_of_mul_le_mul_left hMul hPiPos

private theorem prod_ae_eq_of_iter_cube_le {f₁ f₂ f_mid : ℝ → ℝ → ℝ}
    (h1NN : ∀ t x, 0 ≤ f₁ t x) (h2NN : ∀ t x, 0 ≤ f₂ t x)
    (hCube₁ : Integrable (fun p : ℝ × ℝ => (f₁ p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hCube₂ : Integrable (fun p : ℝ × ℝ => (f₂ p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hCubeMid : Integrable (fun p : ℝ × ℝ => (f_mid p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hCubeMidAvg : Integrable (fun p : ℝ × ℝ => ((f₁ p.1 p.2 + f₂ p.1 p.2) / 2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hMidAE : (fun p : ℝ × ℝ => f_mid p.1 p.2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun p : ℝ × ℝ => (f₁ p.1 p.2 + f₂ p.1 p.2) / 2)
    (hLe : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (f₁ t x) ^ 3) +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (f₂ t x) ^ 3) ≤
      ∫ t in (0 : ℝ)..1, ∫ x : ℝ, (f_mid t x) ^ 3) :
    (fun p : ℝ × ℝ => f₁ p.1 p.2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun p : ℝ × ℝ => f₂ p.1 p.2 := by
  have hMidIntEq : (∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (f_mid p.1 p.2) ^ 3) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ((f₁ p.1 p.2 + f₂ p.1 p.2) / 2) ^ 3 :=
    integral_congr_ae (hMidAE.mono fun p hp => congrArg (· ^ 3) hp)
  have h1 := iter_integral_eq_prod_Ioo (F := fun t x => (f₁ t x) ^ 3) hCube₁
  have h2 := iter_integral_eq_prod_Ioo (F := fun t x => (f₂ t x) ^ 3) hCube₂
  have h3 := iter_integral_eq_prod_Ioo (F := fun t x => (f_mid t x) ^ 3) hCubeMid
  rw [h1, h2, h3, hMidIntEq] at hLe
  exact ae_eq_of_midpoint_cube_eq (fun p => h1NN p.1 p.2) (fun p => h2NN p.1 p.2)
    hCube₁ hCube₂ hCubeMidAvg hLe

private theorem strictSlope_unique_from_mid_bounds {L : ℝ} {G H : ℝ → ℝ}
    {ν₁ ν₂ ν_mid : UnitTime → Measure ℝ} {K₁ K₂ C : ℝ}
    (hL : 1 ≤ L)
    (hReg₁ : TallBridgeRegularLimit L G H ν₁) (hReg₂ : TallBridgeRegularLimit L G H ν₂)
    (hCube₁ : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν₁ p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hCube₂ : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν₂ p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hCubeMid : Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν_mid p.1 p.2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hCubeMidAvg : Integrable (fun p : ℝ × ℝ => ((regularLimitDensity ν₁ p.1 p.2 + regularLimitDensity ν₂ p.1 p.2) / 2) ^ 3)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hMidProdAE : (fun p : ℝ × ℝ => regularLimitDensity ν_mid p.1 p.2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun p : ℝ × ℝ => (regularLimitDensity ν₁ p.1 p.2 + regularLimitDensity ν₂ p.1 p.2) / 2)
    (hK1Le : K₁ + ((Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν₁ t x) ^ 3) + C) ≤
      (K₁ + K₂) / 2 + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_mid t x) ^ 3) + C)
    (hK2Le : K₂ + ((Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν₂ t x) ^ 3) + C) ≤
      (K₁ + K₂) / 2 + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_mid t x) ^ 3) + C) :
    ν₁ = ν₂ :=
  regularLimit_eq_of_density_ae hL hReg₁ hReg₂
    (prod_ae_eq_of_iter_cube_le (regularLimitDensity_props hL hReg₁).2.1
      (regularLimitDensity_props hL hReg₂).2.1 hCube₁ hCube₂ hCubeMid hCubeMidAvg hMidProdAE
      (cube_avg_le_of_sup_bounds hK1Le hK2Le))

private theorem strictSlope_subseq_unique_core {L B R_end A_geo : ℝ} {G H ρ₀ ρ₁ : ℝ → ℝ}
    {ν₁ ν₂ : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hRend : 0 ≤ R_end)
    (hρ₀M : Measurable ρ₀) (hρ₁M : Measurable ρ₁)
    (hρ₀WD : tallRankProfileMeasure G (L ^ (3 / 2 : ℝ)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)))
    (hρ₁WD : tallRankProfileMeasure H (L ^ (3 / 2 : ℝ)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hρ₀Bnd : ∀ x, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ B) (hρ₁Bnd : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ B)
    (hρ₀Supp : ∀ x, R_end < |x| → ρ₀ x = 0) (hρ₁Supp : ∀ x, R_end < |x| → ρ₁ x = 0)
    (hReg₁ : TallBridgeRegularLimit L G H ν₁) (hReg₂ : TallBridgeRegularLimit L G H ν₂)
    (hUp1_geo : ∀ φ, SmoothCompactTest φ → matytsinDualJ ν₁ φ ≤ A_geo)
    (hUp2_geo : ∀ φ, SmoothCompactTest φ → matytsinDualJ ν₂ φ ≤ A_geo)
    (hMidComp : ∀ (ν_mid : UnitTime → Measure ℝ) (K_mid : ℝ),
      TallBridgeRegularLimit L G H ν_mid →
      Integrable (fun p : ℝ × ℝ => (regularLimitDensity ν_mid p.1 p.2) ^ 3)
        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) →
      (∀ ψ, SmoothCompactTest ψ → benamouBrenierDual ν_mid ψ ≤ K_mid) →
      (∀ φ, SmoothCompactTest φ → matytsinDualJ ν₁ φ ≤
        K_mid + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_mid t x) ^ 3) +
        logEnergy ρ₁ - logEnergy ρ₀) ∧
      (∀ φ, SmoothCompactTest φ → matytsinDualJ ν₂ φ ≤
        K_mid + (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν_mid t x) ^ 3) +
        logEnergy ρ₁ - logEnergy ρ₀)) :
    ν₁ = ν₂ := by
  obtain ⟨hCube₁, hBB₁⟩ := matytsinDual_lower_bound hL hReg₁ hB hRend
    hρ₀M hρ₁M (by rw [hReg₁.start]; exact hρ₀WD) (by rw [hReg₁.finish]; exact hρ₁WD)
    hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hUp1_geo
  obtain ⟨hCube₂, hBB₂⟩ := matytsinDual_lower_bound hL hReg₂ hB hRend
    hρ₀M hρ₁M (by rw [hReg₂.start]; exact hρ₀WD) (by rw [hReg₂.finish]; exact hρ₁WD)
    hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hUp2_geo
  have hZeroTest : SmoothCompactTest (fun _ _ => (0 : ℝ)) :=
    smoothCompactTest_of_contDiffTop zero_lt_one contDiff_const fun _ _ _ => rfl
  have hNe1 : {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₁ ψ = r}.Nonempty :=
    ⟨benamouBrenierDual ν₁ (fun _ _ => 0), _, hZeroTest, rfl⟩
  have hNe2 : {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₂ ψ = r}.Nonempty :=
    ⟨benamouBrenierDual ν₂ (fun _ _ => 0), _, hZeroTest, rfl⟩
  have hBdd1 : BddAbove {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₁ ψ = r} :=
    ⟨A_geo - (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x, (regularLimitDensity ν₁ t x) ^ 3) - logEnergy ρ₁ + logEnergy ρ₀,
      by rintro _ ⟨ψ, hψ, rfl⟩; linarith only [hBB₁ ψ hψ]⟩
  have hBdd2 : BddAbove {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₂ ψ = r} :=
    ⟨A_geo - (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x, (regularLimitDensity ν₂ t x) ^ 3) - logEnergy ρ₁ + logEnergy ρ₀,
      by rintro _ ⟨ψ, hψ, rfl⟩; linarith only [hBB₂ ψ hψ]⟩
  obtain ⟨hMidReg, hMidProdAE, hCubeMidAvg, hCubeMid, hMidBB⟩ :=
    regularLimit_midpoint_props hL hReg₁ hReg₂ hCube₁ hCube₂
      (fun ψ hψ => le_csSup hBdd1 ⟨ψ, hψ, rfl⟩) (fun ψ hψ => le_csSup hBdd2 ⟨ψ, hψ, rfl⟩)
  obtain ⟨hUp1_mid, hUp2_mid⟩ := hMidComp
    (fun t => ENNReal.ofReal (1 / 2) • ν₁ t + ENNReal.ofReal (1 / 2) • ν₂ t)
    ((sSup {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₁ ψ = r} +
      sSup {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₂ ψ = r}) / 2)
    hMidReg hCubeMid hMidBB
  have hBB1_mid := (matytsinDual_lower_bound hL hReg₁ hB hRend
    hρ₀M hρ₁M (by rw [hReg₁.start]; exact hρ₀WD) (by rw [hReg₁.finish]; exact hρ₁WD)
    hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hUp1_mid).2
  have hBB2_mid := (matytsinDual_lower_bound hL hReg₂ hB hRend
    hρ₀M hρ₁M (by rw [hReg₂.start]; exact hρ₀WD) (by rw [hReg₂.finish]; exact hρ₁WD)
    hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hUp2_mid).2
  have hK1Le := csSup_add_le_of_forall hNe1
    (c := (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν₁ t x) ^ 3) + (logEnergy ρ₁ - logEnergy ρ₀))
    (rhs := (sSup {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₁ ψ = r} +
        sSup {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₂ ψ = r}) / 2 +
      (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ,
        (regularLimitDensity (fun t => ENNReal.ofReal (1 / 2) • ν₁ t + ENNReal.ofReal (1 / 2) • ν₂ t) t x) ^ 3) +
      (logEnergy ρ₁ - logEnergy ρ₀))
    (by rintro _ ⟨ψ, hψ, rfl⟩; have := hBB1_mid ψ hψ; linarith only [this])
  have hK2Le := csSup_add_le_of_forall hNe2
    (c := (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (regularLimitDensity ν₂ t x) ^ 3) + (logEnergy ρ₁ - logEnergy ρ₀))
    (rhs := (sSup {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₁ ψ = r} +
        sSup {r | ∃ ψ, SmoothCompactTest ψ ∧ benamouBrenierDual ν₂ ψ = r}) / 2 +
      (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ,
        (regularLimitDensity (fun t => ENNReal.ofReal (1 / 2) • ν₁ t + ENNReal.ofReal (1 / 2) • ν₂ t) t x) ^ 3) +
      (logEnergy ρ₁ - logEnergy ρ₀))
    (by rintro _ ⟨ψ, hψ, rfl⟩; have := hBB2_mid ψ hψ; linarith only [this])
  exact strictSlope_unique_from_mid_bounds hL hReg₁ hReg₂ hCube₁ hCube₂ hCubeMid hCubeMidAvg hMidProdAE
    hK1Le hK2Le

/-- **Strict-Slope Uniqueness (Part 4)**:
For any `δ > 0`, any two regular subsequential limits `ν₁, ν₂` for `(L, strictSlopeProfile δ G, strictSlopeProfile δ H)`
along exact aspect-ratio sequences `k₁, k₂` are IDENTICAL (`ν₁ = ν₂`), hence the full sequence
converges (`∃ ν, IsTallFixedBridgeLimit L (strictSlopeProfile δ G) (strictSlopeProfile δ H) ν`). -/
theorem strictSlope_exists_fixedBridgeLimit {L U δ : ℝ} {G H : ℝ → ℝ}
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ)
    (hG : TallRectangleEndpointProfile L U G) (hH : TallRectangleEndpointProfile L U H) :
    ∃ ν : UnitTime → Measure ℝ,
      IsTallFixedBridgeLimit L (strictSlopeProfile δ G) (strictSlopeProfile δ H) ν := by
  have hU'0 : 0 ≤ U + 2 * δ * L ^ (1 / 2 : ℝ) := by positivity
  have hRend0 : 0 ≤ (U + 2 * δ * L ^ (1 / 2 : ℝ)) * L + (U + 2 * δ * L ^ (1 / 2 : ℝ)) + 1 := by positivity
  have hGδ := tallRectangleEndpointProfile_strictSlope hL hU hδ hG
  have hHδ := tallRectangleEndpointProfile_strictSlope hL hU hδ hH
  obtain ⟨ρ₀, hρ₀M, hρ₀Int, hρ₀WD, hρ₀Bnd, hρ₀Supp⟩ := cleanStrictSlopeDensity hL hU hδ hG
  obtain ⟨ρ₁, hρ₁M, hρ₁Int, hρ₁WD, hρ₁Bnd, hρ₁Supp⟩ := cleanStrictSlopeDensity hL hU hδ hH
  obtain ⟨μ_geo, hGeoReg, hGeoCube, hGeoBB⟩ := geodesicProfile_regularLimit_and_action hL hU hδ hG hH
  refine isTallFixedBridgeLimit_of_unique_subseq hL hU'0 hGδ hHδ ?_
  intro k₁ k₂ hk₁Mono hk₂Mono hk₁Exact hk₂Exact ν₁ ν₂ hReg₁ hReg₂ hConv₁ hConv₂
  exact strictSlope_subseq_unique_core hL (by positivity : 0 ≤ 1 / δ) hRend0
    hρ₀M hρ₁M hρ₀WD hρ₁WD hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hReg₁ hReg₂
    (strictSlope_upper_from_competitor hL hU hδ hG hH hρ₀M hρ₁M hρ₀Int hρ₁Int hρ₀WD hρ₁WD
      hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hk₁Mono hk₁Exact hGeoReg hGeoCube hGeoBB hReg₁ hConv₁)
    (strictSlope_upper_from_competitor hL hU hδ hG hH hρ₀M hρ₁M hρ₀Int hρ₁Int hρ₀WD hρ₁WD
      hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hk₂Mono hk₂Exact hGeoReg hGeoCube hGeoBB hReg₂ hConv₂)
    (fun ν_mid K_mid hMidReg hCubeMid hMidBB =>
      ⟨strictSlope_upper_from_competitor hL hU hδ hG hH hρ₀M hρ₁M hρ₀Int hρ₁Int hρ₀WD hρ₁WD
        hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hk₁Mono hk₁Exact hMidReg hCubeMid hMidBB hReg₁ hConv₁,
       strictSlope_upper_from_competitor hL hU hδ hG hH hρ₀M hρ₁M hρ₀Int hρ₁Int hρ₀WD hρ₁WD
        hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hk₂Mono hk₂Exact hMidReg hCubeMid hMidBB hReg₂ hConv₂⟩)

/-! ### Part 5: Transfer to Arbitrary `TallRectangleEndpointProfile L U` and `hasTallFixedBridgeLimits` -/

/-- **Unconditional Fixed-Boundary Hydrodynamic Limit (Lemma 8.1 / `HasTallFixedBridgeLimits`)**:
for every `L ≥ 1`, `U ≥ 0`, and every pair of admissible boundary profiles
`G H : TallRectangleEndpointProfile L U`, the fixed-boundary tall non-intersecting Brownian bridge
ensemble converges unconditionally to a unique weakly continuous deterministic measure-valued flow. -/
theorem hasTallFixedBridgeLimits : HasTallFixedBridgeLimits := by
  intro L hL U hU G H hG hH
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM1 : 1 ≤ M := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  refine isTallFixedBridgeLimit_of_unique_subseq hL hU hG hH ?_
  intro k₁ k₂ hk₁Mono hk₂Mono hk₁Exact hk₂Exact ν₁ ν₂ hReg₁ hReg₂ hConv₁ hConv₂
  -- Helper: comparing any subsequential limit `ν` against `ν_δ` for `δ = ε / (8 * M)` gives `TallTailApprox (ε / 2)`!
  have hCloseToDelta {kSeq : ℕ → ℕ} {ν ν_δ : UnitTime → Measure ℝ} {ε : ℝ} (hε : 0 < ε)
      (hkMono : StrictMono kSeq)
      (hkExact : ∀ j, ∃ n, kSeq j ≤ n ∧ (n : ℝ) = M * (kSeq j : ℝ))
      (hConv : TallSubseqConverges L G H kSeq ν)
      (hLimδ : IsTallFixedBridgeLimit L (strictSlopeProfile (ε / (8 * M)) G) (strictSlopeProfile (ε / (8 * M)) H) ν_δ)
      (t : UnitTime) :
      TallTailApprox (ε / 2) (fun z => (ν t).real (Ici z)) (fun z => (ν_δ t).real (Ici z)) := by
    let δ : ℝ := ε / (8 * M)
    have hδPos : 0 < δ := by dsimp only [δ]; positivity
    let G_δ := strictSlopeProfile δ G
    let H_δ := strictSlopeProfile δ H
    have hGδ := tallRectangleEndpointProfile_strictSlope hL hU hδPos hG
    have hHδ := tallRectangleEndpointProfile_strictSlope hL hU hδPos hH
    have hkAtTop : Tendsto kSeq atTop atTop := hkMono.tendsto_atTop
    have hEv1 := hConv (ε / 8) (by positivity) (1 / 8) (by norm_num)
    have hEv2 := hkAtTop.eventually (hLimδ.converges (ε / 8) (by positivity) (1 / 8) (by norm_num))
    have hEvPos := hkAtTop.eventually (eventually_gt_atTop (0 : ℕ))
    obtain ⟨j, hkPos, hSub1, hSub2⟩ := (hEvPos.and (hEv1.and hEv2)).exists
    let k : ℕ := kSeq j
    obtain ⟨n, hkn, hRatio⟩ := hkExact j
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPos
    have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkR.ne').mpr hRatio
    have hS_pos : 0 < tallBridgeHeightScale k := tallBridgeHeightScale_pos hkPos
    obtain ⟨E₁, hE₁Meas, hE₁Pr, hE₁Good⟩ := hSub1 n hkn hRatio
    obtain ⟨Eδ, hEδMeas, hEδPr, hEδGood⟩ := hSub2 n hkn hRatio
    let a := tallFixedBridgeEndpoint G k n
    let b := tallFixedBridgeEndpoint H k n
    let a_δ := tallFixedBridgeEndpoint G_δ k n
    let b_δ := tallFixedBridgeEndpoint H_δ k n
    have haStrict : StrictAnti a := fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hG.2.1 hij) hS_pos
    have hbStrict : StrictAnti b := fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hH.2.1 hij) hS_pos
    have haδStrict : StrictAnti a_δ := fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hGδ.2.1 hij) hS_pos
    have hbδStrict : StrictAnti b_δ := fun _ _ hij =>
      mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hkPos hMass hHδ.2.1 hij) hS_pos
    have hRefClose (J : ℝ → ℝ) :
        TallTailApprox (ε / 8)
          (tallEmpiricalTail k (fun i => tallFixedBridgeEndpoint J k n i / tallBridgeHeightScale k))
          (tallEmpiricalTail k (fun i => tallFixedBridgeEndpoint (strictSlopeProfile δ J) k n i / tallBridgeHeightScale k)) := by
      rw [tallFixedBridgeEndpoint_normalized hkPos, tallFixedBridgeEndpoint_normalized hkPos]
      have hPt (i : Fin n) : |tallRankReferenceSample J k n i - tallRankReferenceSample (strictSlopeProfile δ J) k n i| ≤ ε / 8 := by
        unfold tallRankReferenceSample strictSlopeProfile
        have hEq : J (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ) -
            (J (tallRectangleRank k i.val) - δ * tallRectangleRank k i.val - tallRectangleRank k i.val / (k : ℝ)) =
            δ * tallRectangleRank k i.val := by ring
        rw [hEq]
        have hr := tallRectangleRank_mem (k := k) i
        rw [hMass] at hr
        rw [abs_of_nonneg (mul_nonneg hδPos.le hr.1)]
        calc δ * tallRectangleRank k i.val ≤ δ * M := mul_le_mul_of_nonneg_left hr.2 hδPos.le
          _ = ε / 8 := by dsimp only [δ]; field_simp [hM0.ne']
      intro z
      constructor
      · refine (sub_le_self _ (by positivity)).trans (tallEmpiricalTail_le_of_inclusion fun i hi => ?_)
        have := (abs_le.mp (hPt i)).1; linarith only [this, hi]
      · refine (tallEmpiricalTail_le_of_inclusion fun i hi => ?_).trans (le_add_of_nonneg_right (by positivity))
        have := (abs_le.mp (hPt i)).2; linarith only [this, hi]
    have hTailOrd (u : UnitTime) : Antitone (fun z => (ν_δ u).real (Ici z)) := by
      haveI : IsFiniteMeasure (ν_δ u) := ⟨by rw [hLimδ.total]; exact ENNReal.ofReal_lt_top⟩
      exact fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
    have hTailMass (u : UnitTime) (z : ℝ) : (ν_δ u).real (Ici z) ∈ Icc 0 ((n : ℝ) / (k : ℝ)) := by
      haveI : IsFiniteMeasure (ν_δ u) := ⟨by rw [hLimδ.total]; exact ENNReal.ofReal_lt_top⟩
      refine ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq ?_⟩
      rw [hMass, measureReal_def, hLimδ.total, ENNReal.toReal_ofReal hM0.le]
    obtain ⟨G_tr, hGtrMeas, hGtrPr, hGtrGood⟩ := freeBridge_uniform_tail_transfer
      (a := a) (b := b) (a' := a_δ) (b' := b_δ) (S := tallBridgeHeightScale k)
      (η := ε / 8) (β := ε / 8) (θ := 3 * ε / 8)
      hkPos hS_pos (by positivity) (by positivity) (by linarith)
      haStrict hbStrict haδStrict hbδStrict
      (hRefClose G) (hRefClose H) hTailOrd hTailMass hEδMeas hEδGood
    haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure a b) :=
      freeOrderedBridgeMeasure_isProbability haStrict hbStrict
    have hInterPr : (freeOrderedBridgeMeasure a b).real (E₁ ∩ G_tr)ᶜ ≤ 3 / 8 := by
      rw [compl_inter]
      refine (measureReal_union_le _ _).trans ?_
      linarith only [hE₁Pr, hGtrPr, hEδPr]
    have hNonempty : (E₁ ∩ G_tr).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hInterPr
      norm_num at hInterPr
    obtain ⟨p, hp1, hp2⟩ := hNonempty
    have hTr := ((hE₁Good p hp1).2 t).swap.trans ((hGtrGood p hp2).2 t)
    rwa [show ε / 8 + 3 * ε / 8 = ε / 2 by ring] at hTr
  -- Conclude `ν₁ t = ν₂ t` for every `t : UnitTime` via `measure_eq_of_tallTailApprox`!
  funext t
  refine measure_eq_of_tallTailApprox (by rw [hReg₁.total]; exact ENNReal.ofReal_ne_top)
    (by rw [hReg₂.total]; exact ENNReal.ofReal_ne_top) fun ε hε => ?_
  obtain ⟨ν_δ, hLimδ⟩ := strictSlope_exists_fixedBridgeLimit hL hU (show 0 < ε / (8 * M) by positivity) hG hH
  have h1 := hCloseToDelta hε hk₁Mono hk₁Exact hConv₁ hLimδ t
  have h2 := hCloseToDelta hε hk₂Mono hk₂Exact hConv₂ hLimδ t
  have hTr := h1.trans h2.swap
  rwa [show ε / 2 + ε / 2 = ε by ring] at hTr

end

end AggarwalHuang
