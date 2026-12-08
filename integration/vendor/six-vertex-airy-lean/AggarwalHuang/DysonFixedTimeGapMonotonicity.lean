import AHPortCompat
import AggarwalHuang.BridgeEndpointSmoothing
import AggarwalHuang.DysonBridgeScaling
import AggarwalHuang.DysonGapComparison
import AggarwalHuang.HermitianBrownianModulus
import AggarwalHuang.SmallSupportDysonLemma424FixedTime
import AggarwalHuang.UnitBridgeGapComparison
import SixVertexJams.HermitianDysonTransition

/-!
# Fixed-time Dyson gap monotonicity, Weyl perturbation, and packed-configuration propagation

This module proves the fixed-time Dyson Brownian motion ingredients used for
Section 7.4–7.5 (`Proposition 7.7`, `Lemma 7.x`) and Section 15.1 (`Proposition 15.1`):
1. `exists_dysonMotion_weyl_coupling` (height perturbation coupling via Weyl's inequality).
2. `dysonMotion_chapman_kolmogorov` (semigroup property from `dysonMotion_bridgeMarginal_mixture_rectangle`).
3. `dysonMotion_gap_monotone_spectralGapFailure` (exact gap monotonicity on `closedChamber`
   obtained via `exists_freeBrownianBlock_gapCoupling` + `exists_freeBrownianBlock_rightEndpoint_smoothing`
   in the limit `T → ∞`).
4. `dysonGapFailProb_le_of_approx_gap` (Lemma 7.x / `gap2`),
   `dysonGapFailProb_markov_half` (Lemma 7.x / `pacxi2`),
   `dysonGapFailProb_of_smallWidth` (`packedu1unsmall` from `smallSupport_dysonGap_lemma424_fixed_time`),
   and `blockGapUpward_le_dysonMotion_of_endpointCouplings` (generalized gap-upward comparison).
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory Matrix
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- Operator norm bound for a real diagonal matrix in `HermitianMatrix`. -/
theorem diagonalHermitian_opNorm_le {n : ℕ} {d : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i, |d i| ≤ M) :
    ‖(hermitianOfCoordinates (diagonalHermitianCoordinates d)).val‖ ≤ M := by
  rw [hermitianOfCoordinates_diagonal, cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hApply : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (Matrix.diagonal fun j => (d j : ℂ)) v : EuclideanSpace ℂ (Fin n)) i = (d i : ℂ) * v i := by
    change (WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (Matrix.diagonal fun j => (d j : ℂ)) v)) i = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  rw [hApply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)

/-- Weyl height-perturbation coupling for fixed-time Dyson Brownian motion
(`couplemotion` in Aggarwal–Huang Section 7.5). -/
theorem exists_dysonMotion_weyl_coupling {n : ℕ} {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (x y : closedChamber n) (hxy : ∀ i, |x.val i - y.val i| ≤ M) :
    ∃ π : ProbabilityMeasure ((Fin n → ℝ) × (Fin n → ℝ)),
      (π : Measure ((Fin n → ℝ) × (Fin n → ℝ))).fst = dysonMotionMeasure t x ∧
      (π : Measure ((Fin n → ℝ) × (Fin n → ℝ))).snd = dysonMotionMeasure t y ∧
      ∀ᵐ p ∂(π : Measure ((Fin n → ℝ) × (Fin n → ℝ))), ∀ i, |p.1 i - p.2 i| ≤ M := by
  let γ : Measure (HermitianCoordinate n → ℝ) :=
    Measure.pi fun _ : HermitianCoordinate n => gaussianReal 0 t.toNNReal
  haveI : IsProbabilityMeasure γ := inferInstance
  let fX (z : HermitianCoordinate n → ℝ) : Fin n → ℝ :=
    finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x.val + z))
  let fY (z : HermitianCoordinate n → ℝ) : Fin n → ℝ :=
    finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates y.val + z))
  have hfX : Measurable fX :=
    (continuous_finiteIncreasingEigenvalues.comp
      (continuous_hermitianOfCoordinates.comp (continuous_const.add continuous_id))).measurable
  have hfY : Measurable fY :=
    (continuous_finiteIncreasingEigenvalues.comp
      (continuous_hermitianOfCoordinates.comp (continuous_const.add continuous_id))).measurable
  let pair (z : HermitianCoordinate n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) := (fX z, fY z)
  have hPair : Measurable pair := hfX.prodMk hfY
  haveI : IsProbabilityMeasure (γ.map pair) := Measure.isProbabilityMeasure_map hPair.aemeasurable
  refine ⟨⟨γ.map pair, inferInstance⟩, ?_, ?_, ?_⟩
  · change (γ.map pair).map Prod.fst = dysonMotionMeasure t x
    rw [Measure.map_map measurable_fst hPair, ← hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure ht x,
      hermitianGaussianSpectralMeasure_eq_centered_map]
    rfl
  · change (γ.map pair).map Prod.snd = dysonMotionMeasure t y
    rw [Measure.map_map measurable_snd hPair, ← hermitianGaussianSpectralMeasure_eq_dysonMotionMeasure ht y,
      hermitianGaussianSpectralMeasure_eq_centered_map]
    rfl
  · have hClosed : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, |p.1 i - p.2 i| ≤ M} := by
      have hEq : {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, |p.1 i - p.2 i| ≤ M} =
          ⋂ i : Fin n, {p | |p.1 i - p.2 i| ≤ M} := by ext p; simp
      rw [hEq]
      exact isClosed_iInter fun i =>
        isClosed_le (((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_snd)).abs continuous_const
    change ∀ᵐ p ∂(γ.map pair), ∀ i, |p.1 i - p.2 i| ≤ M
    rw [ae_map_iff hPair.aemeasurable hClosed.measurableSet]
    refine ae_of_all _ fun z i => ?_
    have hWeyl := finiteIncreasingEigenvalues_abs_sub_le_opNorm
      (hermitianOfCoordinates (diagonalHermitianCoordinates x.val + z))
      (hermitianOfCoordinates (diagonalHermitianCoordinates y.val + z)) i
    refine hWeyl.trans ?_
    have hDiff : (hermitianOfCoordinates (diagonalHermitianCoordinates x.val + z)).val -
        (hermitianOfCoordinates (diagonalHermitianCoordinates y.val + z)).val =
        (hermitianOfCoordinates (diagonalHermitianCoordinates (fun j => x.val j - y.val j))).val := by
      rw [hermitianOfCoordinates_add, hermitianOfCoordinates_add]
      have hSub : (hermitianOfCoordinates (diagonalHermitianCoordinates x.val)).val -
          (hermitianOfCoordinates (diagonalHermitianCoordinates y.val)).val =
          (hermitianOfCoordinates (diagonalHermitianCoordinates (fun j => x.val j - y.val j))).val := by
        rw [hermitianOfCoordinates_diagonal, hermitianOfCoordinates_diagonal,
          hermitianOfCoordinates_diagonal]
        ext a b
        by_cases hab : a = b <;> simp [hab]
      change ((hermitianOfCoordinates (diagonalHermitianCoordinates x.val)).val +
        (hermitianOfCoordinates z).val) -
        ((hermitianOfCoordinates (diagonalHermitianCoordinates y.val)).val +
        (hermitianOfCoordinates z).val) = _
      rw [add_sub_add_right_eq_sub, hSub]
    rw [hDiff]
    exact diagonalHermitian_opNorm_le hM hxy

/-- Chapman–Kolmogorov semigroup identity for `dysonMotionMeasure`. -/
theorem dysonMotion_chapman_kolmogorov {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : closedChamber n) {F : Set (Fin n → ℝ)} (hF : MeasurableSet F) :
    dysonMotionMeasure (s + t) x F =
      ∫⁻ y, (if hy : Monotone y then dysonMotionMeasure t ⟨y, hy⟩ F else 0)
        ∂dysonMotionMeasure s x := by
  have hRect := dysonMotion_bridgeMarginal_mixture_rectangle (n := n) (s := s) (t := t)
    hs ht x (E := univ) hF
  have hLHS :
      (∫⁻ z in F, ∫⁻ y in univ, ENNReal.ofReal (dysonBridgeDensity s t x.val y z)
        ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
        ∂dysonMotionMeasure (s + t) x) =
      dysonMotionMeasure (s + t) x F := by
    have hAE : ∀ᵐ z ∂(dysonMotionMeasure (s + t) x).restrict F,
        (∫⁻ y in univ, ENNReal.ofReal (dysonBridgeDensity s t x.val y z)
          ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))) = 1 := by
      filter_upwards [(ae_mem_strictChamber_dysonMotionMeasure (s + t) x).filter_mono
        (ae_mono Measure.restrict_le_self)] with z hz
      have hProb : IsProbabilityMeasure (dysonBridgeMarginalMeasure s t x ⟨z, hz.monotone⟩) :=
        dysonBridgeMarginalMeasure_isProbabilityMeasure hs ht x ⟨z, hz.monotone⟩
      rw [← dysonBridgeDensity_apply x ⟨z, hz.monotone⟩ MeasurableSet.univ]
      exact measure_univ
    rw [lintegral_congr_ae hAE, lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [hLHS] at hRect
  rw [hRect]
  unfold dysonMotionMeasure
  let μ : Measure (Fin n → ℝ) := volume.restrict (strictChamber n)
  let W (u : ℝ) (a b : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal (chamberHeatDensity u a b)
  have hMeasInt : Measurable (fun y : Fin n → ℝ => ∫⁻ z in F, W t y z ∂μ) := by
    have hWt : Measurable (Function.uncurry (fun (y z : Fin n → ℝ) => W t y z)) :=
      (((continuous_normalizedHeatKernel_endpoints ht).mul
        ((continuous_vandermonde_det.comp continuous_snd).pow 2)).measurable.ennreal_ofReal)
    exact hWt.lintegral_prod_right'
  have hMeasIf : Measurable (fun y : Fin n → ℝ =>
      if hy : Monotone y then (μ.withDensity (W t y)) F else 0) := by
    have hEq : (fun y : Fin n → ℝ => if hy : Monotone y then (μ.withDensity (W t y)) F else 0) =
        (closedChamber n).indicator (fun y => ∫⁻ z in F, W t y z ∂μ) := by
      funext y
      by_cases hy : Monotone y
      · simp only [dif_pos hy, indicator_of_mem (show y ∈ closedChamber n from hy), withDensity_apply _ hF]
      · simp only [dif_neg hy, indicator_of_notMem (show y ∉ closedChamber n from hy)]
    rw [hEq]
    exact hMeasInt.indicator isClosed_monotone.measurableSet
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_chamberHeatDensity hs _).ennreal_ofReal hMeasIf,
    Measure.restrict_univ]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (isOpen_strictChamber n).measurableSet] with y hy
  have hyM : Monotone y := (show StrictMono y from hy).monotone
  simp only [Pi.mul_apply, dif_pos hyM, withDensity_apply _ hF, W, μ]

/-- Reversed evaluation of `freeBrownianBlockLaw` at interior unit time `u`
equals `dysonBridgeMarginalMeasure u (1 - u)` on any measurable set. -/
theorem freeBlock_evalRev_eq_marginal {m : ℕ}
    (x z : strictChamber (m + 1)) (u : UnitTime) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1)
    {E : Set (Fin (m + 1) → ℝ)} (hE : MeasurableSet E) :
    (freeBrownianBlockLaw (x.val ∘ Fin.rev) (z.val ∘ Fin.rev)
      (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse z.prop) :
      Measure (Block m)) ((fun p : Block m => fun i : Fin (m + 1) => p i.rev u) ⁻¹' E) =
    dysonBridgeMarginalMeasure u (1 - (u : ℝ)) ⟨x.val, x.prop.monotone⟩ ⟨z.val, z.prop.monotone⟩ E := by
  let X : closedChamber (m + 1) := ⟨x.val, x.prop.monotone⟩
  let Z : closedChamber (m + 1) := ⟨z.val, z.prop.monotone⟩
  have hX : (x.val ∘ Fin.rev) ∘ Fin.rev = x.val := by funext i; simp
  have hZ : (z.val ∘ Fin.rev) ∘ Fin.rev = z.val := by funext i; simp
  have hMeasRev : Measurable (fun p : Block m => fun i : Fin (m + 1) => p i.rev u) :=
    Measurable.of_eval fun i => (continuous_eval_const u).measurable.comp (measurable_pi_apply i.rev)
  rw [freeBrownianBlockLaw_eq_reverse, hX, hZ,
    ← closedBridge_map_interiorTime X Z u hu hu',
    closedNonintersectingUnitBridgeLaw_eq_of_strict,
    Measure.map_apply (continuous_reverseBlock m).measurable (hMeasRev hE),
    Measure.map_apply (continuous_observeBridgeFamily u).measurable hE]
  have hSetEq : reverseBlock ⁻¹' ((fun p : Block m => fun i : Fin (m + 1) => p i.rev u) ⁻¹' E) =
      observeBridgeFamily u ⁻¹' E := by
    ext p
    simp only [mem_preimage]
    have hFun : (fun i : Fin (m + 1) => reverseBlock p i.rev u) = observeBridgeFamily u p := by
      funext i
      simp [reverseBlock, observeBridgeFamily]
    rw [hFun]
  rw [hSetEq]
  rfl

/-- Helper: if `x` and `y` have ordered adjacent differences `x_{k+1} - x_k ≤ y_{k+1} - y_k + δ`,
then for any `a ≤ b`, `x b - x a ≤ y b - y a + (b - a) * δ`. -/
theorem sub_le_sub_of_adjacent_le {n : ℕ} {x y : Fin n → ℝ} {δ : ℝ}
    (hAdj : ∀ k : Fin (n - 1),
      x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ ≤
      y ⟨k.val + 1, by omega⟩ - y ⟨k.val, by omega⟩ + δ) :
    ∀ (a b : Fin n), a ≤ b →
      x b - x a ≤ y b - y a + ((b.val - a.val : ℕ) : ℝ) * δ := by
  intro a b hab
  have hInd : ∀ d : ℕ, (hd : a.val + d < n) →
      x ⟨a.val + d, hd⟩ - x a ≤ y ⟨a.val + d, hd⟩ - y a + (d : ℝ) * δ := by
    intro d hd
    induction d with
    | zero => simp [Fin.eta]
    | succ d ih =>
      have hPrev := ih (by omega)
      have hStep := hAdj ⟨a.val + d, by omega⟩
      dsimp only at hStep
      have hFinEq : (⟨a.val + d + 1, by omega⟩ : Fin n) = ⟨a.val + (d + 1), hd⟩ :=
        Fin.ext (show a.val + d + 1 = a.val + (d + 1) by omega)
      rw [hFinEq] at hStep
      push_cast
      linarith only [hPrev, hStep]
  have hEq : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have h := hInd (b.val - a.val) (by omega)
  have hFin : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b := Fin.ext hEq
  rw [hFin] at h
  exact h

/-- Elementary gap lower bound: for `i < j < n / 2`, `((j+1)^(2/3) - (i+1)^(2/3)) ≥ (1/2) * n^(-1/3)`. -/
theorem onScaleRankHeight_sub_ge {n : ℕ} {i j : Fin n} (hij : i < j) :
    (1 / 2 : ℝ) * ((n : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ onScaleRankHeight j - onScaleRankHeight i := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hjLe : ((j.val : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show j.val + 1 ≤ n by omega)
  have hiPos : 0 < (i.val : ℝ) + 1 := by positivity
  have hjPos : 0 < (j.val : ℝ) + 1 := by positivity
  have hDiff : (1 : ℝ) ≤ ((j.val : ℝ) + 1) - ((i.val : ℝ) + 1) := by
    have : i.val + 1 ≤ j.val := hij
    have hCast : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast this
    linarith only [hCast]
  -- By concavity of `t ↦ t^(2/3)`, `(b^(2/3) - a^(2/3)) ≥ (2/3) * b^(-1/3) * (b - a)` for `0 < a ≤ b`.
  have hConc : (2 / 3 : ℝ) * ((j.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) *
      (((j.val : ℝ) + 1) - ((i.val : ℝ) + 1)) ≤
      ((j.val : ℝ) + 1) ^ (2 / 3 : ℝ) - ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ) := by
    have hMvt := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (2 / 3 : ℝ))
      (fun t => (2 / 3 : ℝ) * t ^ (2 / 3 - 1 : ℝ))
      (show (i.val : ℝ) + 1 < (j.val : ℝ) + 1 by exact_mod_cast (Nat.add_lt_add_right hij 1))
      (fun t ht => (Real.continuousAt_rpow_const t (2 / 3 : ℝ) (Or.inl (hiPos.trans_le ht.1).ne')).continuousWithinAt)
      (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (hiPos.trans ht.1).ne'))
    obtain ⟨c, hc, hSlope⟩ := hMvt
    have hcPos : 0 < c := hiPos.trans hc.1
    have hExp : (2 / 3 - 1 : ℝ) = -(1 / 3 : ℝ) := by norm_num
    rw [hExp] at hSlope
    have hMono : ((j.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hcPos hc.2.le (by norm_num)
    have hPosDiff : 0 < ((j.val : ℝ) + 1) - ((i.val : ℝ) + 1) := by linarith only [hDiff]
    have hEq := (eq_div_iff hPosDiff.ne').mp hSlope
    rw [← hEq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMono (by norm_num)) hPosDiff.le
  have hNmono : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ((j.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hjPos hjLe (by norm_num)
  have h1 : (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (2 / 3 : ℝ) * ((j.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) * (((j.val : ℝ) + 1) - ((i.val : ℝ) + 1)) := by
    have hA := mul_le_mul_of_nonneg_left hNmono (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hB := le_mul_of_one_le_right (by positivity : 0 ≤ (2 / 3 : ℝ) * ((j.val : ℝ) + 1) ^ (-(1 / 3 : ℝ))) hDiff
    exact hA.trans hB
  have hPowNN : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hn.le _
  change (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤
    ((j.val : ℝ) + 1) ^ (2 / 3 : ℝ) - ((i.val : ℝ) + 1) ^ (2 / 3 : ℝ)
  linarith only [h1, hConc, hPowNN]

/-- Generalized gap-upward comparison for a bridge measure against Dyson Brownian motion
(generalizing `blockGapTail_le_dysonMotion_of_endpointCouplings` from `Ici r` to any
gap-upward-closed measurable pair `(A, A')`). -/
theorem blockGapUpward_le_dysonMotion_of_endpointCouplings {m : ℕ}
    (x : strictChamber (m + 1)) (u : UnitTime) (hu : 0 < (u : ℝ)) (hu' : (u : ℝ) < 1)
    (original : Measure (Block m)) {e : ℝ}
    {A A' : Set (Fin (m + 1) → ℝ)} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hA_mono : ∀ v w : Fin (m + 1) → ℝ,
      (∀ i : Fin m, v i.succ - v i.castSucc ≤ w i.succ - w i.castSucc) →
      v ∈ A → w ∈ A)
    (hUpward : ∀ v w : Fin (m + 1) → ℝ,
      (∀ i : Fin (m + 1), |v i - w i| ≤ e) → v ∈ A → w ∈ A')
    {error : ℝ≥0∞}
    (hCouple : ∀ z : strictChamber (m + 1),
      ∃ (ξ ζ : Measure (Block m × Block m)) (smoothed : Measure (Block m)),
        ξ.fst = original ∧ ξ.snd = smoothed ∧ ζ.fst = smoothed ∧
        ζ.snd = (freeBrownianBlockLaw (x.val ∘ Fin.rev) (z.val ∘ Fin.rev)
          (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse z.prop) :
          Measure (Block m)) ∧
        (∀ᵐ p ∂ξ, blockGapsLe p.1 p.2) ∧
        ζ {p | ¬ ∀ i, |p.1 i u - p.2 i u| ≤ e} ≤ error) :
    original ((fun p : Block m => fun i : Fin (m + 1) => p i.rev u) ⁻¹' A) ≤
      dysonMotionMeasure u ⟨x.val, x.prop.monotone⟩ A' + error := by
  let evalRev (p : Block m) : Fin (m + 1) → ℝ := fun i => p i.rev u
  have hEvalRev : Measurable evalRev :=
    Measurable.of_eval fun i => (continuous_eval_const u).measurable.comp (measurable_pi_apply i.rev)
  let t := 1 - (u : ℝ)
  let X : closedChamber (m + 1) := ⟨x.val, x.prop.monotone⟩
  let M := dysonMotionMeasure ((u : ℝ) + t) X
  let p_val := original (evalRev ⁻¹' A)
  have ht : 0 < t := sub_pos.mpr hu'
  haveI : IsProbabilityMeasure M := dysonMotionMeasure_isProbability (add_pos hu ht) X
  change p_val ≤ dysonMotionMeasure u X A' + error
  rw [← dysonMotion_bridgeMarginal_mixture hu ht X hA']
  let G (z : Fin (m + 1) → ℝ) := ∫⁻ y in A', ENNReal.ofReal
    (dysonBridgeDensity u t X.val y z) ∂((volume : Measure (Fin (m + 1) → ℝ)).restrict (strictChamber _))
  change p_val ≤ (∫⁻ z, G z ∂M) + error
  rw [← show (∫⁻ _, p_val ∂M) = p_val by simp, ← show (∫⁻ _, error ∂M) = error by simp,
    ← lintegral_add_right _ measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_mem_strictChamber_dysonMotionMeasure ((u : ℝ) + t) X] with z hz
  let Z : strictChamber (m + 1) := ⟨z, hz⟩
  obtain ⟨ξ, ζ, sm, h₁, h₂, h₃, h₄, hO, hN⟩ := hCouple Z
  have hStep1 : original (evalRev ⁻¹' A) ≤ sm (evalRev ⁻¹' A) := by
    rw [← h₁, ← h₂, Measure.fst_apply (hEvalRev hA), Measure.snd_apply (hEvalRev hA)]
    refine measure_mono_ae ?_
    filter_upwards [hO] with p hp hpA
    refine hA_mono (evalRev p.1) (evalRev p.2) (fun i => ?_) hpA
    have hLt : i.succ.rev < i.castSucc.rev := Fin.rev_lt_rev.mpr (Fin.castSucc_lt_succ (i := i))
    exact hp i.succ.rev i.castSucc.rev hLt u
  have hStep2 : sm (evalRev ⁻¹' A) ≤
      (freeBrownianBlockLaw (x.val ∘ Fin.rev) (Z.val ∘ Fin.rev)
        (strictAnti_endpoint_reverse x.prop) (strictAnti_endpoint_reverse Z.prop) : Measure (Block m))
        (evalRev ⁻¹' A') + error := by
    rw [← h₃, ← h₄, Measure.fst_apply (hEvalRev hA), Measure.snd_apply (hEvalRev hA')]
    let Bad : Set (Block m × Block m) := {p | ¬ ∀ i, |p.1 i u - p.2 i u| ≤ e}
    have hSub : Prod.fst ⁻¹' (evalRev ⁻¹' A) ⊆ Prod.snd ⁻¹' (evalRev ⁻¹' A') ∪ Bad := by
      intro p hp
      by_cases hBad : p ∈ Bad
      · exact Or.inr hBad
      · left
        have hGood : ∀ i, |p.1 i u - p.2 i u| ≤ e := by
          simpa only [Bad, mem_setOf_eq, not_not] using hBad
        exact hUpward (evalRev p.1) (evalRev p.2) (fun i => hGood i.rev) hp
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add_right hN _))
  have hComb := hStep1.trans hStep2
  rw [freeBlock_evalRev_eq_marginal x Z u hu hu' hA',
    dysonBridgeDensity_apply X ⟨z, Z.prop.monotone⟩ hA'] at hComb
  exact hComb

/-- `spectralGapFailure` is upward-closed under adjacent gap ordering. -/
theorem spectralGapFailure_mono_gap {m : ℕ} {R η : ℝ} {v w : Fin (m + 1) → ℝ}
    (hAdj : ∀ i : Fin m, v i.succ - v i.castSucc ≤ w i.succ - w i.castSucc)
    (hv : v ∈ spectralGapFailure (m + 1) R η) :
    w ∈ spectralGapFailure (m + 1) R η := by
  obtain ⟨i, j, hij, hj, hLt⟩ := hv
  refine ⟨i, j, hij, hj, hLt.trans_le ?_⟩
  have hSub := sub_le_sub_of_adjacent_le (x := v) (y := w) (δ := 0) (fun k => by
    rw [add_zero]
    exact hAdj k)
    j.rev i.rev (Fin.rev_le_rev.mpr hij.le)
  simpa only [mul_zero, add_zero] using hSub

/-- Height perturbation shifts the slope parameter of `spectralGapFailure` by `4 (m+1)^(1/3) e`. -/
theorem spectralGapFailure_shift_of_dist {m : ℕ} {R η e : ℝ} (he : 0 ≤ e)
    {v w : Fin (m + 1) → ℝ} (hDist : ∀ i, |v i - w i| ≤ e)
    (hv : v ∈ spectralGapFailure (m + 1) (R + 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * e) η) :
    w ∈ spectralGapFailure (m + 1) R η := by
  obtain ⟨i, j, hij, hj, hLt⟩ := hv
  refine ⟨i, j, hij, hj, ?_⟩
  have hDiff : v i.rev - v j.rev ≤ w i.rev - w j.rev + 2 * e := by
    have h1 := (abs_le.mp (hDist i.rev)).2
    have h2 := (abs_le.mp (hDist j.rev)).1
    linarith only [h1, h2]
  have hGap := onScaleRankHeight_sub_ge (n := m + 1) hij
  have hPos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hCancel : ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hPos]; norm_num
  have h2e : 2 * e ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * e *
      (onScaleRankHeight j - onScaleRankHeight i) := by
    have hMul := mul_le_mul_of_nonneg_left hGap
      (show 0 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * e by positivity)
    refine le_trans ?_ hMul
    have hEq : 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * e *
        ((1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) = 2 * e := by
      calc
        4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * e *
            ((1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)))
          = 2 * e * (((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
        _ = 2 * e := by rw [hCancel, mul_one]
    rw [hEq]
  nlinarith only [hLt, hDiff, h2e]

/-- Fixed-time Dyson gap monotonicity on `strictChamber` (`gapmotion` in Section 7.5):
if adjacent gaps of `x` are at most those of `y`, then `dysonMotionMeasure s x`
has at most the `spectralGapFailure` probability of `dysonMotionMeasure s y`. -/
theorem dysonMotion_gap_monotone_spectralGapFailure_of_strict {m : ℕ} {s : ℝ} (hs : 0 < s)
    (x y : strictChamber (m + 1))
    (hGap : ∀ i : Fin m, x.val i.succ - x.val i.castSucc ≤ y.val i.succ - y.val i.castSucc)
    (R η : ℝ) :
    dysonMotionMeasure s ⟨x.val, x.prop.monotone⟩ (spectralGapFailure (m + 1) R η) ≤
      dysonMotionMeasure s ⟨y.val, y.prop.monotone⟩ (spectralGapFailure (m + 1) R η) := by
  let X : closedChamber (m + 1) := ⟨x.val, x.prop.monotone⟩
  let Y : closedChamber (m + 1) := ⟨y.val, y.prop.monotone⟩
  -- First prove for every strict slope shift `δ > 0`: `LHS(R + δ) ≤ RHS(R)`.
  have hShift : ∀ δ > (0 : ℝ),
      dysonMotionMeasure s X (spectralGapFailure (m + 1) (R + δ) η) ≤
        dysonMotionMeasure s Y (spectralGapFailure (m + 1) R η) := by
    intro δ hδ
    suffices hEps : ∀ ε > (0 : ℝ),
        dysonMotionMeasure s X (spectralGapFailure (m + 1) (R + δ) η) ≤
          dysonMotionMeasure s Y (spectralGapFailure (m + 1) R η) + ENNReal.ofReal ε by
      by_contra hNot
      have hGt := lt_of_not_ge hNot
      obtain ⟨r, hrPos, hrLt⟩ : ∃ r : ℝ, 0 < r ∧
          dysonMotionMeasure s Y (spectralGapFailure (m + 1) R η) + ENNReal.ofReal r <
            dysonMotionMeasure s X (spectralGapFailure (m + 1) (R + δ) η) := by
        haveI : IsProbabilityMeasure (dysonMotionMeasure s Y) := dysonMotionMeasure_isProbability hs Y
        haveI : IsProbabilityMeasure (dysonMotionMeasure s X) := dysonMotionMeasure_isProbability hs X
        have hFinY : dysonMotionMeasure s Y (spectralGapFailure (m + 1) R η) ≠ ⊤ :=
          measure_ne_top _ _
        have hFinX : dysonMotionMeasure s X (spectralGapFailure (m + 1) (R + δ) η) ≠ ⊤ :=
          measure_ne_top _ _
        let diff := (dysonMotionMeasure s X (spectralGapFailure (m + 1) (R + δ) η)).toReal -
          (dysonMotionMeasure s Y (spectralGapFailure (m + 1) R η)).toReal
        have hDiffPos : 0 < diff := sub_pos.mpr ((ENNReal.toReal_lt_toReal hFinY hFinX).mpr hGt)
        refine ⟨diff / 2, half_pos hDiffPos, ?_⟩
        rw [← ENNReal.ofReal_toReal hFinY, ← ENNReal.ofReal_toReal hFinX,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (half_pos hDiffPos).le]
        exact ENNReal.ofReal_lt_ofReal_iff (by
          have := ENNReal.toReal_nonneg (a := dysonMotionMeasure s Y (spectralGapFailure (m + 1) R η))
          dsimp only [diff] at hDiffPos ⊢; linarith only [this, hDiffPos]) |>.mpr (by
          dsimp only [diff]; linarith only [hDiffPos])
      exact hrLt.not_ge (hEps r hrPos)
    intro ε hε
    let M : ℝ := (∑ i : Fin (m + 1), |x.val i - y.val i|) + 1
    have hMpos : 0 < M := by dsimp only [M]; positivity
    have hxyM (i : Fin (m + 1)) : |x.val i - y.val i| ≤ M := by
      have h1 : |x.val i - y.val i| ≤ ∑ j : Fin (m + 1), |x.val j - y.val j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (x.val j - y.val j)) (Finset.mem_univ i)
      dsimp only [M]; linarith only [h1]
    let C_err : ℝ := 8 * ((m + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) * (m : ℝ) * M * s / δ
    have hCerr0 : 0 ≤ C_err := by dsimp only [C_err]; positivity
    let T : ℝ := max (2 * s) (C_err / ε + 1)
    have hT2s : 2 * s ≤ T := le_max_left _ _
    have hTpos : 0 < T := by linarith only [hs, hT2s]
    have hTsub : 0 < T - s := by linarith only [hs, hT2s]
    have hCerrLe : C_err / T ≤ ε := by
      have hTge : C_err / ε < T := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      rw [div_le_iff₀ hTpos]
      have h1 := (div_lt_iff₀ hε).mp hTge
      linarith only [h1]
    let c : ℝ := Real.sqrt T
    have hcPos : 0 < c := Real.sqrt_pos.mpr hTpos
    have hcSq : c ^ 2 = T := Real.sq_sqrt hTpos.le
    let uVal : ℝ := s / T
    have huPos : 0 < uVal := div_pos hs hTpos
    have huLt1 : uVal < 1 := (div_lt_one hTpos).mpr (by linarith only [hs, hT2s])
    let u : UnitTime := ⟨uVal, ⟨huPos.le, huLt1.le⟩⟩
    have hEqS : c ^ 2 * (u : ℝ) = s := by
      change c ^ 2 * (s / T) = s; rw [hcSq]; field_simp [hTpos.ne']
    have hEqT : c ^ 2 * (1 - (u : ℝ)) = T - s := by
      change c ^ 2 * (1 - s / T) = T - s; rw [hcSq]; field_simp [hTpos.ne']
    -- Couple terminal states `(z, z')` at time `T` via Weyl's inequality.
    obtain ⟨π, hπL, hπR, hπWeyl⟩ := exists_dysonMotion_weyl_coupling hTpos hMpos.le X Y hxyM
    have hA_meas : MeasurableSet (spectralGapFailure (m + 1) (R + δ) η) :=
      (isOpen_spectralGapFailure _ _ _).measurableSet
    have hB_meas : MeasurableSet (spectralGapFailure (m + 1) R η) :=
      (isOpen_spectralGapFailure _ _ _).measurableSet
    -- Express both sides as mixtures over `π` via `dysonMotion_bridgeMarginal_mixture`.
    have hSumT : s + (T - s) = T := by ring
    have hLHS_eq : dysonMotionMeasure s X (spectralGapFailure (m + 1) (R + δ) η) =
        ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
          (∫⁻ w in spectralGapFailure (m + 1) (R + δ) η,
            ENNReal.ofReal (dysonBridgeDensity s (T - s) X.val w p.1)
              ∂((volume : Measure (Fin (m + 1) → ℝ)).restrict (strictChamber (m + 1))))
          ∂(π : Measure _) := by
      rw [← dysonMotion_bridgeMarginal_mixture hs hTsub X hA_meas, hSumT, ← hπL]
      have hMeasG : Measurable (fun z : Fin (m + 1) → ℝ =>
          ∫⁻ w in spectralGapFailure (m + 1) (R + δ) η,
            ENNReal.ofReal (dysonBridgeDensity s (T - s) X.val w z)
              ∂((volume : Measure (Fin (m + 1) → ℝ)).restrict (strictChamber (m + 1)))) :=
        (measurable_dysonBridgeDensity hs hTsub X.val).ennreal_ofReal.lintegral_prod_left'
      rw [Measure.fst, lintegral_map hMeasG measurable_fst]
    have hRHS_eq : dysonMotionMeasure s Y (spectralGapFailure (m + 1) R η) =
        ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
          (∫⁻ w in spectralGapFailure (m + 1) R η,
            ENNReal.ofReal (dysonBridgeDensity s (T - s) Y.val w p.2)
              ∂((volume : Measure (Fin (m + 1) → ℝ)).restrict (strictChamber (m + 1))))
          ∂(π : Measure _) := by
      rw [← dysonMotion_bridgeMarginal_mixture hs hTsub Y hB_meas, hSumT, ← hπR]
      have hMeasG : Measurable (fun z : Fin (m + 1) → ℝ =>
          ∫⁻ w in spectralGapFailure (m + 1) R η,
            ENNReal.ofReal (dysonBridgeDensity s (T - s) Y.val w z)
              ∂((volume : Measure (Fin (m + 1) → ℝ)).restrict (strictChamber (m + 1)))) :=
        (measurable_dysonBridgeDensity hs hTsub Y.val).ennreal_ofReal.lintegral_prod_left'
      rw [Measure.snd, lintegral_map hMeasG measurable_snd]
    rw [hLHS_eq, hRHS_eq]
    haveI : IsProbabilityMeasure (π : Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))) := π.prop
    rw [← show (∫⁻ _, ENNReal.ofReal ε ∂(π : Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))) = ENNReal.ofReal ε by simp,
      ← lintegral_add_right _ measurable_const]
    have hStrictL : ∀ᵐ p ∂π.toMeasure, StrictMono p.1 := by
      have h1 : ∀ᵐ z : Fin (m + 1) → ℝ ∂(Measure.map Prod.fst π.toMeasure), StrictMono z := by
        simpa only [← hπL, Measure.fst, strictChamber, Set.mem_setOf_eq] using ae_mem_strictChamber_dysonMotionMeasure T X
      exact (ae_map_iff measurable_fst.aemeasurable (isOpen_strictChamber (m + 1)).measurableSet).mp h1
    have hStrictR : ∀ᵐ p ∂π.toMeasure, StrictMono p.2 := by
      have h1 : ∀ᵐ z : Fin (m + 1) → ℝ ∂(Measure.map Prod.snd π.toMeasure), StrictMono z := by
        simpa only [← hπR, Measure.snd, strictChamber, Set.mem_setOf_eq] using ae_mem_strictChamber_dysonMotionMeasure T Y
      exact (ae_map_iff measurable_snd.aemeasurable (isOpen_strictChamber (m + 1)).measurableSet).mp h1
    refine lintegral_mono_ae ?_
    filter_upwards [hπWeyl, hStrictL, hStrictR] with p hpW hpL hpR
    -- Bridge-marginal comparison for fixed terminal pair `(p.1, p.2)` with `|p.1 i - p.2 i| ≤ M`.
    let z : strictChamber (m + 1) := ⟨p.1, hpL⟩
    let z' : strictChamber (m + 1) := ⟨p.2, hpR⟩
    let z''Val (i : Fin (m + 1)) : ℝ := p.2 i + 2 * M * (i.val : ℝ)
    have hz''Strict : StrictMono z''Val := fun i j hij => by
      dsimp only [z''Val]
      have h1 := hpR hij
      have h2 : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij.le
      nlinarith only [h1, h2, hMpos]
    let z'' : strictChamber (m + 1) := ⟨z''Val, hz''Strict⟩
    -- Scale to unit time `[0, 1]` by `c⁻¹`.
    let sx : strictChamber (m + 1) :=
      ⟨fun i => c⁻¹ * x.val i, fun _ _ hij => mul_lt_mul_of_pos_left (x.prop hij) (inv_pos.mpr hcPos)⟩
    let sy : strictChamber (m + 1) :=
      ⟨fun i => c⁻¹ * y.val i, fun _ _ hij => mul_lt_mul_of_pos_left (y.prop hij) (inv_pos.mpr hcPos)⟩
    let sz : strictChamber (m + 1) :=
      ⟨fun i => c⁻¹ * z.val i, fun _ _ hij => mul_lt_mul_of_pos_left (z.prop hij) (inv_pos.mpr hcPos)⟩
    let sz' : strictChamber (m + 1) :=
      ⟨fun i => c⁻¹ * z'.val i, fun _ _ hij => mul_lt_mul_of_pos_left (z'.prop hij) (inv_pos.mpr hcPos)⟩
    let sz'' : strictChamber (m + 1) :=
      ⟨fun i => c⁻¹ * z''.val i, fun _ _ hij => mul_lt_mul_of_pos_left (z''.prop hij) (inv_pos.mpr hcPos)⟩
    -- Step A: Gap coupling between `(sx ∘ rev, sz ∘ rev)` and `(sy ∘ rev, sz'' ∘ rev)`.
    have hGapX_rev : ∀ i : Fin m, endpointGap (sx.val ∘ Fin.rev) i ≤ endpointGap (sy.val ∘ Fin.rev) i := by
      intro i
      unfold endpointGap
      simp only [Function.comp_apply, sx, sy]
      rw [← mul_sub, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hcPos).le
      let k : Fin m := i.rev
      have hk1 : i.castSucc.rev = k.succ := by ext; simp [k, Fin.val_rev]; omega
      have hk2 : i.succ.rev = k.castSucc := by ext; simp [k, Fin.val_rev]
      rw [hk1, hk2]
      exact hGap k
    have hGapZ_rev : ∀ i : Fin m, endpointGap (sz.val ∘ Fin.rev) i ≤ endpointGap (sz''.val ∘ Fin.rev) i := by
      intro i
      unfold endpointGap
      simp only [Function.comp_apply, sz, sz'']
      rw [← mul_sub, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hcPos).le
      let k : Fin m := i.rev
      have hk1 : i.castSucc.rev = k.succ := by ext; simp [k, Fin.val_rev]; omega
      have hk2 : i.succ.rev = k.castSucc := by ext; simp [k, Fin.val_rev]
      rw [hk1, hk2]
      dsimp only [z, z'', z''Val]
      have h1 := (abs_le.mp (hpW k.succ)).2
      have h2 := (abs_le.mp (hpW k.castSucc)).1
      simp only [Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
      linarith only [h1, h2]
    obtain ⟨ξ, hξL, hξR, hξOrd⟩ := exists_freeBrownianBlock_gapCoupling
      (strictAnti_endpoint_reverse sx.prop) (strictAnti_endpoint_reverse sz.prop)
      (strictAnti_endpoint_reverse sy.prop) (strictAnti_endpoint_reverse sz''.prop)
      hGapX_rev hGapZ_rev
    -- Step B: Right-endpoint smoothing between `(sy ∘ rev, sz'' ∘ rev)` and `(sy ∘ rev, sz' ∘ rev)`.
    let d_u : ℝ := c⁻¹ * (2 * M * (m : ℝ))
    let e_u : ℝ := δ / (4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * c)
    have he_u : 0 < e_u := by dsimp only [e_u]; positivity
    have hLo_rev : (sz'.val ∘ Fin.rev) ≤ (sz''.val ∘ Fin.rev) := fun i => by
      simp only [Function.comp_apply, sz', sz'', z', z'', z''Val]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hcPos).le
      have h0 : 0 ≤ 2 * M * ((i.rev.val : ℕ) : ℝ) := by positivity
      linarith only [h0]
    have hHi_rev : ∀ i, (sz''.val ∘ Fin.rev) i ≤ (sz'.val ∘ Fin.rev) i + d_u := fun i => by
      simp only [Function.comp_apply, sz', sz'', z', z'', z''Val, d_u]
      rw [mul_add]
      apply add_le_add_right
      have hi : ((i.rev.val : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.rev.isLt
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by positivity)) (inv_pos.mpr hcPos).le
    obtain ⟨ζ, hζL, hζR, hζErr⟩ := exists_freeBrownianBlock_rightEndpoint_smoothing
      (strictAnti_endpoint_reverse sy.prop) (strictAnti_endpoint_reverse sz'.prop)
      (strictAnti_endpoint_reverse sz''.prop) hLo_rev hHi_rev u he_u
    -- Combine Steps A and B on unit-time scaled `spectralGapFailure`!
    let A_u := spectralGapFailure (m + 1) (c⁻¹ * (R + δ)) (c⁻¹ * η)
    let B_u := spectralGapFailure (m + 1) (c⁻¹ * R) (c⁻¹ * η)
    have hA_u_meas : MeasurableSet A_u := (isOpen_spectralGapFailure _ _ _).measurableSet
    have hB_u_meas : MeasurableSet B_u := (isOpen_spectralGapFailure _ _ _).measurableSet
    let evalRev (q : Block m) : Fin (m + 1) → ℝ := fun i => q i.rev u
    have hEvalRev : Measurable evalRev :=
      Measurable.of_eval fun i => (continuous_eval_const u).measurable.comp (measurable_pi_apply i.rev)
    have h1 : (freeBrownianBlockLaw (sx.val ∘ Fin.rev) (sz.val ∘ Fin.rev)
        (strictAnti_endpoint_reverse sx.prop) (strictAnti_endpoint_reverse sz.prop) : Measure (Block m))
        (evalRev ⁻¹' A_u) ≤
        (freeBrownianBlockLaw (sy.val ∘ Fin.rev) (sz''.val ∘ Fin.rev)
        (strictAnti_endpoint_reverse sy.prop) (strictAnti_endpoint_reverse sz''.prop) : Measure (Block m))
        (evalRev ⁻¹' A_u) := by
      rw [← hξL, ← hξR, Measure.fst_apply (hEvalRev hA_u_meas), Measure.snd_apply (hEvalRev hA_u_meas)]
      refine measure_mono_ae ?_
      filter_upwards [hξOrd] with q hq hqA
      refine spectralGapFailure_mono_gap (fun i => ?_) hqA
      exact hq i.succ.rev i.castSucc.rev (Fin.rev_lt_rev.mpr (Fin.castSucc_lt_succ (i := i))) u
    have h2 : (freeBrownianBlockLaw (sy.val ∘ Fin.rev) (sz''.val ∘ Fin.rev)
        (strictAnti_endpoint_reverse sy.prop) (strictAnti_endpoint_reverse sz''.prop) : Measure (Block m))
        (evalRev ⁻¹' A_u) ≤
        (freeBrownianBlockLaw (sy.val ∘ Fin.rev) (sz'.val ∘ Fin.rev)
        (strictAnti_endpoint_reverse sy.prop) (strictAnti_endpoint_reverse sz'.prop) : Measure (Block m))
        (evalRev ⁻¹' B_u) + ENNReal.ofReal ε := by
      rw [← hζL, ← hζR, Measure.fst_apply (hEvalRev hA_u_meas), Measure.snd_apply (hEvalRev hB_u_meas)]
      let Bad : Set (Block m × Block m) := {q | ¬ ∀ i, |q.1 i u - q.2 i u| ≤ e_u}
      have hSub : Prod.fst ⁻¹' (evalRev ⁻¹' A_u) ⊆ Prod.snd ⁻¹' (evalRev ⁻¹' B_u) ∪ Bad := by
        intro q hq
        by_cases hBad : q ∈ Bad
        · exact Or.inr hBad
        · left
          have hGood : ∀ i, |q.1 i u - q.2 i u| ≤ e_u := by
            simpa only [Bad, mem_setOf_eq, not_not] using hBad
          have hSlopeEq : c⁻¹ * (R + δ) = c⁻¹ * R + 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * e_u := by
            dsimp only [e_u]
            have hPowNe : ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
            field_simp [hcPos.ne', hPowNe]
          rw [show A_u = spectralGapFailure (m + 1) (c⁻¹ * R + 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * e_u)
            (c⁻¹ * η) by simp only [A_u, hSlopeEq]] at hq
          exact spectralGapFailure_shift_of_dist he_u.le (fun i => hGood i.rev) hq
      have hErrLe : ENNReal.ofReal (((m : ℝ) + 1) * (u : ℝ) * d_u / e_u) ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        have hEqErr : ((m : ℝ) + 1) * (u : ℝ) * d_u / e_u = C_err / T := by
          change ((m : ℝ) + 1) * (s / T) * (c⁻¹ * (2 * M * (m : ℝ))) /
            (δ / (4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * c)) = C_err / T
          dsimp only [C_err]
          have hPowSplit : ((m + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) =
              ((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
            have hCast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [← hCast]
            conv_rhs => lhs; rw [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
            norm_num
          rw [hPowSplit]
          field_simp [hcPos.ne', hTpos.ne', hδ.ne']
          ring
        rw [hEqErr]
        exact hCerrLe
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add_right (hζErr.trans hErrLe) _))
    have hUnit := h1.trans h2
    -- Convert both sides back from unit time to physical time `(s, T - s)` via `dysonBridgeMarginalMeasure_map_mul`!
    have hConv (a b : strictChamber (m + 1)) (sa sb : strictChamber (m + 1))
        (hsa : ∀ i, sa.val i = c⁻¹ * a.val i) (hsb : ∀ i, sb.val i = c⁻¹ * b.val i)
        (R₀ : ℝ) :
        (freeBrownianBlockLaw (sa.val ∘ Fin.rev) (sb.val ∘ Fin.rev)
          (strictAnti_endpoint_reverse sa.prop) (strictAnti_endpoint_reverse sb.prop) : Measure (Block m))
          (evalRev ⁻¹' spectralGapFailure (m + 1) (c⁻¹ * R₀) (c⁻¹ * η)) =
        ∫⁻ w in spectralGapFailure (m + 1) R₀ η,
          ENNReal.ofReal (dysonBridgeDensity s (T - s) a.val w b.val)
            ∂((volume : Measure (Fin (m + 1) → ℝ)).restrict (strictChamber (m + 1))) := by
      rw [freeBlock_evalRev_eq_marginal sa sb u huPos huLt1 (isOpen_spectralGapFailure _ _ _).measurableSet]
      have hScA : scaleChamberPoint c hcPos.le ⟨sa.val, sa.prop.monotone⟩ = ⟨a.val, a.prop.monotone⟩ := by
        apply Subtype.ext; funext i; change c * sa.val i = a.val i
        rw [hsa i]; field_simp [hcPos.ne']
      have hScB : scaleChamberPoint c hcPos.le ⟨sb.val, sb.prop.monotone⟩ = ⟨b.val, b.prop.monotone⟩ := by
        apply Subtype.ext; funext i; change c * sb.val i = b.val i
        rw [hsb i]; field_simp [hcPos.ne']
      have hMap := dysonBridgeMarginalMeasure_map_mul hcPos huPos (sub_pos.mpr huLt1)
        ⟨sa.val, sa.prop.monotone⟩ ⟨sb.val, sb.prop.monotone⟩ sb.prop
      rw [hEqS, hEqT, hScA, hScB] at hMap
      have hPre : (fun w : Fin (m + 1) → ℝ => fun i => c * w i) ⁻¹' spectralGapFailure (m + 1) R₀ η =
          spectralGapFailure (m + 1) (c⁻¹ * R₀) (c⁻¹ * η) := by
        have h := preimage_mul_spectralGapFailure (n := m + 1) hcPos (c⁻¹ * R₀) (c⁻¹ * η)
        rwa [mul_inv_cancel_left₀ hcPos.ne', mul_inv_cancel_left₀ hcPos.ne'] at h
      rw [← hPre, ← Measure.map_apply (f := fun (w : Fin (m+1) → ℝ) i => c * w i)
        (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
        (isOpen_spectralGapFailure _ _ _).measurableSet, hMap,
        dysonBridgeDensity_apply ⟨a.val, a.prop.monotone⟩ ⟨b.val, b.prop.monotone⟩
          (isOpen_spectralGapFailure _ _ _).measurableSet]
    rw [hConv x z sx sz (fun _ => rfl) (fun _ => rfl) (R + δ),
      hConv y z' sy sz' (fun _ => rfl) (fun _ => rfl) R] at hUnit
    exact hUnit
  -- Remove `δ > 0` by expressing the open set `spectralGapFailure R η` as `⋃ k, spectralGapFailure (R + 1/(k+1)) η`.
  have hUnion : spectralGapFailure (m + 1) R η =
      ⋃ k : ℕ, spectralGapFailure (m + 1) (R + 1 / ((k : ℝ) + 1)) η := by
    ext w
    simp only [mem_iUnion, spectralGapFailure, mem_setOf_eq]
    constructor
    · rintro ⟨i, j, hij, hj, hLt⟩
      have hGapPos : 0 < onScaleRankHeight j - onScaleRankHeight i :=
        (by positivity : (0 : ℝ) < (1 / 2) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))).trans_le
          (onScaleRankHeight_sub_ge hij)
      let margin := (w i.rev - w j.rev) - (R * (onScaleRankHeight j - onScaleRankHeight i) + η * onScaleInverseRank i)
      have hMarginPos : 0 < margin := sub_pos.mpr hLt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hMarginPos hGapPos)
      refine ⟨k, i, j, hij, hj, ?_⟩
      have h1 := (lt_div_iff₀ hGapPos).mp hk
      dsimp only [margin] at h1
      linarith only [h1]
    · rintro ⟨k, i, j, hij, hj, hLt⟩
      have hGapPos : 0 ≤ onScaleRankHeight j - onScaleRankHeight i :=
        (by positivity : (0 : ℝ) ≤ (1 / 2) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))).trans
          (onScaleRankHeight_sub_ge hij)
      refine ⟨i, j, hij, hj, ?_⟩
      have hStep : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) * (onScaleRankHeight j - onScaleRankHeight i) := by positivity
      linarith only [hLt, hStep]
  have hMono : Monotone (fun k : ℕ => spectralGapFailure (m + 1) (R + 1 / ((k : ℝ) + 1)) η) := by
    intro a b hab
    apply spectralGapFailure_mono_threshold _ le_rfl
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hab) 1)
  conv_lhs => rw [hUnion, hMono.measure_iUnion]
  exact iSup_le fun k => hShift (1 / ((k : ℝ) + 1)) (by positivity)

/-- Fixed-time Dyson gap monotonicity on all of `closedChamber (m + 1)`. -/
theorem dysonMotion_gap_monotone_spectralGapFailure {m : ℕ} {s : ℝ} (hs : 0 < s)
    (x y : closedChamber (m + 1))
    (hGap : ∀ i : Fin m, x.val i.succ - x.val i.castSucc ≤ y.val i.succ - y.val i.castSucc)
    (R η : ℝ) :
    dysonMotionMeasure s x (spectralGapFailure (m + 1) R η) ≤
      dysonMotionMeasure s y (spectralGapFailure (m + 1) R η) := by
  have hShift : ∀ δ > (0 : ℝ),
      dysonMotionMeasure s x (spectralGapFailure (m + 1) (R + δ) η) ≤
        dysonMotionMeasure s y (spectralGapFailure (m + 1) R η) := by
    intro δ hδ
    let eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have heps (k : ℕ) : 0 < eps k := by dsimp only [eps]; positivity
    let xk (k : ℕ) : strictChamber (m + 1) :=
      ⟨fun i => x.val i + eps k * (i.val : ℝ), fun i j hij => by
        have h1 := x.prop hij.le
        have h2 : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
        nlinarith only [h1, h2, heps k]⟩
    let yk (k : ℕ) : strictChamber (m + 1) :=
      ⟨fun i => y.val i + eps k * (i.val : ℝ), fun i j hij => by
        have h1 := y.prop hij.le
        have h2 : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
        nlinarith only [h1, h2, heps k]⟩
    have hxTend : Tendsto (fun k => (⟨(xk k).val, (xk k).prop.monotone⟩ : closedChamber (m + 1))) atTop (𝓝 x) := by
      apply tendsto_subtype_rng.mpr
      rw [tendsto_pi_nhds]
      intro i
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0)).mul_const (i.val : ℝ))
    have hLawX := ((continuous_dysonMotionLaw hs).tendsto x).comp hxTend
    have hLiminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLawX
      (isOpen_spectralGapFailure (m + 1) (R + δ) η)
    refine hLiminf.trans (liminf_le_of_frequently_le' ?_)
    have hSmall : ∀ᶠ k : ℕ in atTop,
        4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (eps k * (m : ℝ)) ≤ δ := by
      have hLim : Tendsto (fun k : ℕ => 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (eps k * (m : ℝ))) atTop (𝓝 0) := by
        simpa only [zero_mul, mul_zero] using
          ((tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0)).mul_const (m : ℝ)).const_mul
            (4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))
      exact (hLim.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le
    refine (hSmall.mono fun k hk => ?_).frequently
    have hGapK : ∀ i : Fin m, (xk k).val i.succ - (xk k).val i.castSucc ≤
        (yk k).val i.succ - (yk k).val i.castSucc := fun i => by
      dsimp only [xk, yk]
      have h1 := hGap i
      linarith only [h1]
    have hMonoK := dysonMotion_gap_monotone_spectralGapFailure_of_strict hs (xk k) (yk k) hGapK (R + δ) η
    -- Bound `dysonMotionMeasure s (yk k) (R + δ)` by `dysonMotionMeasure s y R` via Weyl!
    have hyDist (i : Fin (m + 1)) : |(yk k).val i - y.val i| ≤ eps k * (m : ℝ) := by
      dsimp only [yk]
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (heps k).le
    obtain ⟨π, hπL, hπR, hπW⟩ := exists_dysonMotion_weyl_coupling hs (by positivity)
      ⟨(yk k).val, (yk k).prop.monotone⟩ y hyDist
    have hWeylStep : dysonMotionMeasure s ⟨(yk k).val, (yk k).prop.monotone⟩ (spectralGapFailure (m + 1) (R + δ) η) ≤
        dysonMotionMeasure s y (spectralGapFailure (m + 1) R η) := by
      rw [← hπL, ← hπR, Measure.fst_apply (isOpen_spectralGapFailure _ _ _).measurableSet,
        Measure.snd_apply (isOpen_spectralGapFailure _ _ _).measurableSet]
      refine measure_mono_ae ?_
      filter_upwards [hπW] with p hp hpFail
      have hSub := spectralGapFailure_mono_threshold (add_le_add_right hk R) le_rfl hpFail
      exact spectralGapFailure_shift_of_dist (by positivity) hp hSub
    exact hMonoK.trans hWeylStep
  have hUnion : spectralGapFailure (m + 1) R η =
      ⋃ k : ℕ, spectralGapFailure (m + 1) (R + 1 / ((k : ℝ) + 1)) η := by
    ext w
    simp only [mem_iUnion, spectralGapFailure, mem_setOf_eq]
    constructor
    · rintro ⟨i, j, hij, hj, hLt⟩
      have hGapPos : 0 < onScaleRankHeight j - onScaleRankHeight i :=
        (by positivity : (0 : ℝ) < (1 / 2) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))).trans_le
          (onScaleRankHeight_sub_ge hij)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hLt) hGapPos)
      refine ⟨k, i, j, hij, hj, ?_⟩
      have h1 := (lt_div_iff₀ hGapPos).mp hk
      linarith only [h1]
    · rintro ⟨k, i, j, hij, hj, hLt⟩
      have hGapPos : 0 ≤ onScaleRankHeight j - onScaleRankHeight i :=
        (by positivity : (0 : ℝ) ≤ (1 / 2) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))).trans
          (onScaleRankHeight_sub_ge hij)
      exact ⟨i, j, hij, hj, by nlinarith only [hLt, hGapPos, show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]⟩
  have hMono : Monotone (fun k : ℕ => spectralGapFailure (m + 1) (R + 1 / ((k : ℝ) + 1)) η) := fun a b hab =>
    spectralGapFailure_mono_threshold (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hab) 1)) R) le_rfl
  conv_lhs => rw [hUnion, hMono.measure_iUnion]
  exact iSup_le fun k => hShift (1 / ((k : ℝ) + 1)) (by positivity)

/-! ### Single-time packed probability functional and its propagation lemmas -/

/-- Single-time Dyson gap failure probability at paper time `s * (m + 1)^(1/3)`. -/
def dysonGapFailProb (m : ℕ) (s ω η : ℝ) (x : closedChamber (m + 1)) : ℝ≥0∞ :=
  dysonMotionMeasure (s * onScaleTime (m + 1)) x (spectralGapFailure (m + 1) ω η)

theorem dysonGapFailProb_mono_gap {m : ℕ} {s ω η : ℝ} (hs : 0 < s)
    {x y : closedChamber (m + 1)}
    (hGap : ∀ i : Fin m, x.val i.succ - x.val i.castSucc ≤ y.val i.succ - y.val i.castSucc) :
    dysonGapFailProb m s ω η x ≤ dysonGapFailProb m s ω η y :=
  dysonMotion_gap_monotone_spectralGapFailure (mul_pos hs (onScaleTime_pos (Nat.succ_pos m))) x y hGap ω η

theorem dysonGapFailProb_le_of_dist {m : ℕ} {s ω η δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    {x y : closedChamber (m + 1)} (hDist : ∀ i, |x.val i - y.val i| ≤ δ) :
    dysonGapFailProb m s (ω + 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * δ) η x ≤
      dysonGapFailProb m s ω η y := by
  have ht : 0 < s * onScaleTime (m + 1) := mul_pos hs (onScaleTime_pos (Nat.succ_pos m))
  obtain ⟨π, hπL, hπR, hπW⟩ := exists_dysonMotion_weyl_coupling ht hδ x y hDist
  unfold dysonGapFailProb
  rw [← hπL, ← hπR, Measure.fst_apply (isOpen_spectralGapFailure _ _ _).measurableSet,
    Measure.snd_apply (isOpen_spectralGapFailure _ _ _).measurableSet]
  refine measure_mono_ae ?_
  filter_upwards [hπW] with p hp hpFail
  exact spectralGapFailure_shift_of_dist hδ hp hpFail

/-- Lemma 7.x (`gap2`): approximate gap domination implies packedness with shifted `ω`. -/
theorem dysonGapFailProb_le_of_approx_gap {m : ℕ} {s ω η e : ℝ} (hs : 0 < s) (he : 0 ≤ e)
    {x y : closedChamber (m + 1)}
    (hGap : ∀ i : Fin m, x.val i.succ - x.val i.castSucc ≤ y.val i.succ - y.val i.castSucc + e) :
    dysonGapFailProb m s (ω + 4 * ((m + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) * e) η x ≤
      dysonGapFailProb m s ω η y := by
  let yHat : closedChamber (m + 1) :=
    ⟨fun i => y.val i + (i.val : ℝ) * e, fun i j hij => by
      have h1 := y.prop hij
      have h2 : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
      nlinarith only [h1, h2, he]⟩
  have hAdj : ∀ i : Fin m, x.val i.succ - x.val i.castSucc ≤ yHat.val i.succ - yHat.val i.castSucc := fun i => by
    dsimp only [yHat]
    simp only [Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    linarith only [hGap i]
  have hDist : ∀ i : Fin (m + 1), |yHat.val i - y.val i| ≤ ((m + 1 : ℕ) : ℝ) * e := fun i => by
    dsimp only [yHat]
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) he
  have hStep1 := dysonGapFailProb_mono_gap hs hAdj (ω := ω + 4 * ((m + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) * e) (η := η)
  have hStep2 := dysonGapFailProb_le_of_dist (δ := ((m + 1 : ℕ) : ℝ) * e) hs (by positivity) hDist (ω := ω) (η := η)
  have hExp : 4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) * e) =
      4 * ((m + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) * e := by
    have hPos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hMul : ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add hPos]; norm_num
    calc
      4 * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) * e)
        = 4 * (((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ)) * e := by ring
      _ = 4 * ((m + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) * e := by rw [hMul]
  rw [hExp] at hStep2
  exact hStep1.trans hStep2

/-- Measurability of the superlevel set `{z | ∃ hz, q < dysonGapFailProb m s ω η ⟨z, hz⟩}`. -/
theorem measurableSet_dysonGapFailProb_gt {m : ℕ} {s ω η : ℝ} (hs : 0 < s) (q : ℝ≥0∞) :
    MeasurableSet {z : Fin (m + 1) → ℝ | ∃ hz : Monotone z, q < dysonGapFailProb m s ω η ⟨z, hz⟩} := by
  have ht : 0 < s * onScaleTime (m + 1) := mul_pos hs (onScaleTime_pos (Nat.succ_pos m))
  let F : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun z =>
    if hz : Monotone z then dysonGapFailProb m s ω η ⟨z, hz⟩ else 0
  have hMeasF : Measurable F := by
    let G (z : Fin (m + 1) → ℝ) : ℝ≥0∞ :=
      ∫⁻ w in spectralGapFailure (m + 1) ω η,
        ENNReal.ofReal (chamberHeatDensity (s * onScaleTime (m + 1)) z w)
          ∂((volume : Measure (Fin (m + 1) → ℝ)).restrict (strictChamber (m + 1)))
    have hMeasG : Measurable G :=
      (((continuous_normalizedHeatKernel_endpoints ht).mul
        ((continuous_vandermonde_det.comp continuous_snd).pow 2)).measurable.ennreal_ofReal).lintegral_prod_right'
    have hEq : F = (closedChamber (m + 1)).indicator G := by
      funext z
      by_cases hz : Monotone z
      · simp only [F, dif_pos hz, indicator_of_mem (show z ∈ closedChamber (m + 1) from hz),
          dysonGapFailProb, dysonMotionMeasure,
          withDensity_apply _ (isOpen_spectralGapFailure _ _ _).measurableSet, G]
      · simp only [F, dif_neg hz, indicator_of_notMem (show z ∉ closedChamber (m + 1) from hz)]
    rw [hEq]
    exact hMeasG.indicator isClosed_monotone.measurableSet
  have hSetEq : {z : Fin (m + 1) → ℝ | ∃ hz : Monotone z, q < dysonGapFailProb m s ω η ⟨z, hz⟩} =
      F ⁻¹' Ioi q := by
    ext z
    simp only [mem_setOf_eq, mem_preimage, mem_Ioi, F]
    by_cases hz : Monotone z
    · simp [hz]
    · simp [hz]
  rw [hSetEq]
  exact hMeasF measurableSet_Ioi

/-- Lemma 7.x (`pacxi2`): Chapman–Kolmogorov Markov propagation of single-time packedness. -/
theorem dysonGapFailProb_markov_half {m : ℕ} {s₁ s₂ ω η : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (x : closedChamber (m + 1)) {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqTop : q ≠ ⊤)
    (hp : dysonGapFailProb m (s₁ + s₂) ω η x ≤ p) :
    dysonMotionMeasure (s₁ * onScaleTime (m + 1)) x
      {z : Fin (m + 1) → ℝ | ∃ hz : Monotone z, q < dysonGapFailProb m s₂ ω η ⟨z, hz⟩} ≤ p / q := by
  have ht₁ : 0 < s₁ * onScaleTime (m + 1) := mul_pos hs₁ (onScaleTime_pos (Nat.succ_pos m))
  have ht₂ : 0 < s₂ * onScaleTime (m + 1) := mul_pos hs₂ (onScaleTime_pos (Nat.succ_pos m))
  have hCK := dysonMotion_chapman_kolmogorov ht₁ ht₂ x (isOpen_spectralGapFailure (m + 1) ω η).measurableSet
  rw [← add_mul] at hCK
  let F : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun z =>
    if hz : Monotone z then dysonGapFailProb m s₂ ω η ⟨z, hz⟩ else 0
  have hInt : (∫⁻ y, F y ∂dysonMotionMeasure (s₁ * onScaleTime (m + 1)) x) ≤ p := by
    dsimp only [F, dysonGapFailProb]
    rw [← hCK]
    exact hp
  let S : Set (Fin (m + 1) → ℝ) := {z | ∃ hz : Monotone z, q < dysonGapFailProb m s₂ ω η ⟨z, hz⟩}
  have hS : MeasurableSet S := measurableSet_dysonGapFailProb_gt hs₂ q
  have hLe : q * dysonMotionMeasure (s₁ * onScaleTime (m + 1)) x S ≤
      ∫⁻ y, F y ∂dysonMotionMeasure (s₁ * onScaleTime (m + 1)) x := by
    have hPt : ∀ y : Fin (m + 1) → ℝ, S.indicator (fun _ => q) y ≤ F y := fun y => by
      by_cases hy : y ∈ S
      · rcases hy with ⟨hym, hqLt⟩
        simp only [indicator_of_mem (show y ∈ S from ⟨hym, hqLt⟩), F, dif_pos hym]
        exact hqLt.le
      · simp only [indicator_of_notMem hy, zero_le]
    have h1 := lintegral_mono (μ := dysonMotionMeasure (s₁ * onScaleTime (m + 1)) x) hPt
    rwa [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ] at h1
  exact (ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl hqTop)).mpr
    (by rw [mul_comm]; exact hLe.trans hInt)

/-- Lemma 7.x (`packedu1unsmall`): small initial width implies single-time packedness
at an explicit time `4 * a(ω) * (m + 1)^(1/3)` directly from `smallSupport_dysonGap_lemma424_fixed_time`. -/
theorem dysonGapFailProb_of_smallWidth {ω : ℝ} (hω : 0 < ω) :
    ∃ (a c ξ : ℝ), 0 < a ∧ 0 < c ∧ 0 < ξ ∧ ξ < 1 ∧
      ∀ m : ℕ, ∀ x : closedChamber (m + 1),
        x.val (Fin.last m) - x.val 0 < c * onScaleTime (m + 1) ^ 2 →
        dysonGapFailProb m (4 * a) ω ((Real.log (criticalCount m)) ^ 20) x ≤
          ENNReal.ofReal (ξ⁻¹ * Real.exp (-ξ * (Real.log (criticalCount m)) ^ 2)) := by
  let B : ℝ := max 2 ((25 / ω) ^ 2 + 1)
  have hB : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hBpos : 0 < B := zero_lt_one.trans hB
  obtain ⟨κ, hκPos, hLem⟩ := smallSupport_dysonGap_lemma424_fixed_time hB
  let a : ℝ := (4 * B)⁻¹
  have haPos : 0 < a := by dsimp only [a]; positivity
  let ξ : ℝ := min κ (1 / 2)
  have hξPos : 0 < ξ := lt_min hκPos (by norm_num)
  have hξLt1 : ξ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨a, κ, ξ, haPos, hκPos, hξPos, hξLt1, fun m x hx => ?_⟩
  have h4a : 4 * a = B⁻¹ := by dsimp only [a]; field_simp [hBpos.ne']
  have hIn : 4 * a ∈ Icc B⁻¹ B := by
    rw [h4a]
    exact ⟨le_rfl, (inv_le_one₀ hBpos).mpr hB.le |>.trans hB.le⟩
  have hStep := hLem m (4 * a) hIn x hx
  rw [dysonMotionMeasure_spectralAbsoluteGapFailure_eq
    (mul_pos (mul_pos (by norm_num) haPos) (onScaleTime_pos (Nat.succ_pos m)))] at hStep
  have hCoeff : 25 * Real.sqrt (4 * a) ≤ ω := by
    rw [h4a]
    have hGe : (25 / ω) ^ 2 ≤ B := le_trans (by linarith only) (le_max_right 2 ((25 / ω) ^ 2 + 1))
    have hSq : 25 / ω ≤ Real.sqrt B := by
      have := Real.sqrt_le_sqrt hGe
      rwa [Real.sqrt_sq (by positivity)] at this
    rw [Real.sqrt_inv]
    have hSqrtB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
    have h1 := (div_le_iff₀ hω).mp hSq
    rw [mul_inv_le_iff₀ hSqrtB]
    linarith only [h1]
  have hMono := measure_mono (μ := dysonMotionMeasure (4 * a * onScaleTime (m + 1)) x)
    (spectralGapFailure_mono_threshold (η := (Real.log (criticalCount m)) ^ 20) hCoeff le_rfl)
  refine (hMono.trans hStep).trans (ENNReal.ofReal_le_ofReal ?_)
  have hξLe : ξ ≤ κ := min_le_left _ _
  have hInv : κ⁻¹ ≤ ξ⁻¹ := inv_anti₀ hξPos hξLe
  have hExp : Real.exp (-κ * (Real.log (criticalCount m)) ^ 2) ≤
      Real.exp (-ξ * (Real.log (criticalCount m)) ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hξLe) (sq_nonneg _))
  exact mul_le_mul hInv hExp (Real.exp_pos _).le (inv_pos.mpr hξPos).le

end

end AggarwalHuang

