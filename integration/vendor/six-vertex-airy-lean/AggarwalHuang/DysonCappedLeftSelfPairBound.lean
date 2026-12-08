import AggarwalHuang.DysonIncomingPhaseSelfPairBound
import AggarwalHuang.DysonGraphCountFarStripDividedDifference
import AggarwalHuang.DysonGraphEndpointLogCappedFarIntegral
import AggarwalHuang.DysonSinglePhaseInverseGradientMoment
import AggarwalHuang.DysonRadialEndpointPolynomialGrowth
import AggarwalHuang.NativeReflectedPairLinearOnOpen
import AggarwalHuang.DysonFiniteLeftPrincipalCorrection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Source logarithmic bound for the capped left same-color self-pair -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

private theorem nativeDividedDifferencePair_split_at {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (U V : DysonContourArc a b) {H : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hH : DifferentiableOn ℂ H S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc a b ⊆ S) :
    nativeDividedDifferencePair U V H =
      nativeDividedDifferencePair (U.subarc le_rfl hac hcb) (V.subarc le_rfl hac hcb) H +
      nativeDividedDifferencePair (U.subarc le_rfl hac hcb) (V.subarc hac hcb le_rfl) H +
      nativeDividedDifferencePair (U.subarc hac hcb le_rfl) (V.subarc le_rfl hac hcb) H +
      nativeDividedDifferencePair (U.subarc hac hcb le_rfl) (V.subarc hac hcb le_rfl) H := by
  let U₁ := U.subarc le_rfl hac hcb
  let U₂ := U.subarc hac hcb le_rfl
  let V₁ := V.subarc le_rfl hac hcb
  let V₂ := V.subarc hac hcb le_rfl
  have hab : a ≤ b := hac.trans hcb
  have hJoint := continuousOn_joint_dslope_of_differentiableOn hS hH
  have hInner (v : ℂ) (hv : v ∈ V.path '' Icc a b) :
      U.integral (fun u => dslope H u v) =
        U₁.integral (fun u => dslope H u v) + U₂.integral (fun u => dslope H u v) := by
    have hSlice : ContinuousOn (fun u : ℂ => (u, v)) (U.path '' Icc a b) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hCont : ContinuousOn (fun u : ℂ => dslope H u v) (U.path '' Icc a b) :=
      ContinuousOn.comp (f := fun u : ℂ => (u, v)) (g := fun p : ℂ × ℂ => dslope H p.1 p.2)
        hJoint hSlice (fun u hu => ⟨hU hu, hV hv⟩)
    exact U.integral_eq_add_subarcs hac hcb hCont
  have hProd := U.integrable_dividedDifference_product_on_open hab V hS hH hU hV
  have hP₁ : Integrable (dysonNativeProductKernel U₁ V (dslope H))
      ((volume.restrict (Ioc a c)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict] at hProd ⊢
    exact IntegrableOn.mono_set hProd (Set.prod_mono (Ioc_subset_Ioc_right hcb) subset_rfl)
  have hP₂ : Integrable (dysonNativeProductKernel U₂ V (dslope H))
      ((volume.restrict (Ioc c b)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict] at hProd ⊢
    exact IntegrableOn.mono_set hProd (Set.prod_mono (Ioc_subset_Ioc_left hac) subset_rfl)
  have hOuter₁ := U₁.intervalIntegrable_reverse_outer_of_product_integrable V hac hab (dslope H) hP₁
  have hOuter₂ := U₂.intervalIntegrable_reverse_outer_of_product_integrable V hcb hab (dslope H) hP₂
  have hSplit (g : ℝ → ℂ) (hg : IntervalIntegrable g volume a b) :
      (∫ q in a..b, g q) = (∫ q in a..c, g q) + (∫ q in c..b, g q) := by
    have hL : IntervalIntegrable g volume a c :=
      hg.mono_set (by rw [uIcc_of_le hac, uIcc_of_le hab]; exact Icc_subset_Icc_right hcb)
    have hR : IntervalIntegrable g volume c b :=
      hg.mono_set (by rw [uIcc_of_le hcb, uIcc_of_le hab]; exact Icc_subset_Icc_left hac)
    exact (intervalIntegral.integral_add_adjacent_intervals hL hR).symm
  have hEq : V.integral (fun v => U.integral (fun u => dslope H u v)) =
      V.integral (fun v => U₁.integral (fun u => dslope H u v)) +
      V.integral (fun v => U₂.integral (fun u => dslope H u v)) := by
    unfold DysonContourArc.integral
    have hCongr : (∫ q in a..b, V.velocity q * U.integral (fun u => dslope H u (V.path q))) =
        ∫ q in a..b, (V.velocity q * U₁.integral (fun u => dslope H u (V.path q)) +
          V.velocity q * U₂.integral (fun u => dslope H u (V.path q))) := by
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hab] at hq
      dsimp only
      rw [hInner (V.path q) (mem_image_of_mem _ hq), mul_add]
    exact hCongr.trans (intervalIntegral.integral_add hOuter₁ hOuter₂)
  change V.integral (fun v => U.integral (fun u => dslope H u v)) = _
  rw [hEq]
  have hS₁ := hSplit (fun q => V.velocity q * U₁.integral (fun u => dslope H u (V.path q))) hOuter₁
  have hS₂ := hSplit (fun q => V.velocity q * U₂.integral (fun u => dslope H u (V.path q))) hOuter₂
  change (∫ q in a..b, V.velocity q * U₁.integral (fun u => dslope H u (V.path q))) +
      (∫ q in a..b, V.velocity q * U₂.integral (fun u => dslope H u (V.path q))) = _
  rw [hS₁, hS₂]
  change (nativeDividedDifferencePair U₁ V₁ H + nativeDividedDifferencePair U₁ V₂ H) +
    (nativeDividedDifferencePair U₂ V₁ H + nativeDividedDifferencePair U₂ V₂ H) = _
  ring

private theorem nativeReflectedDividedDifferencePair_split_at {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (U : DysonContourArc a b) {H : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hH : DifferentiableOn ℂ H S)
    (hU : U.path '' Icc a b ⊆ S) (hUC : U.conjugate.path '' Icc a b ⊆ S) :
    let B := U.subarc le_rfl hac hcb
    let L := U.subarc hac hcb le_rfl
    nativeReflectedDividedDifferencePair U U H =
      nativeReflectedDividedDifferencePair B B H +
      2 * nativeReflectedDividedDifferencePair B L H +
      nativeReflectedDividedDifferencePair L L H := by
  intro B L
  have h00 := nativeDividedDifferencePair_split_at hac hcb U U hS hH hU hU
  have h01 := nativeDividedDifferencePair_split_at hac hcb U U.conjugate hS hH hU hUC
  have h10 := nativeDividedDifferencePair_split_at hac hcb U.conjugate U hS hH hUC hU
  have h11 := nativeDividedDifferencePair_split_at hac hcb U.conjugate U.conjugate hS hH hUC hUC
  have hBSub : B.path '' Icc a c ⊆ S :=
    (image_mono (Icc_subset_Icc_right hcb)).trans hU
  have hLSub : L.path '' Icc c b ⊆ S :=
    (image_mono (Icc_subset_Icc_left hac)).trans hU
  have hBCSub : B.conjugate.path '' Icc a c ⊆ S :=
    (image_mono (Icc_subset_Icc_right hcb)).trans hUC
  have hLCSub : L.conjugate.path '' Icc c b ⊆ S :=
    (image_mono (Icc_subset_Icc_left hac)).trans hUC
  have hSwap := nativeReflectedDividedDifferencePair_swap_on_open hcb hac L B hS hH
    hLSub hBSub hLCSub hBCSub
  have hSubConjB : U.conjugate.subarc le_rfl hac hcb = B.conjugate := rfl
  have hSubConjL : U.conjugate.subarc hac hcb le_rfl = L.conjugate := rfl
  rw [hSubConjB, hSubConjL] at h01 h10 h11
  unfold nativeReflectedDividedDifferencePair at hSwap ⊢
  linear_combination h00 - h01 - h10 + h11 + hSwap

private theorem norm_nativeDividedDifferencePair_le_of_integrable {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (H : ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V (dslope H))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    ‖nativeDividedDifferencePair U V H‖ ≤
      ∫ p, ‖dysonNativeProductKernel U V (dslope H) p‖
        ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have hT := U.transpose_product_integrable_and_double_integral_eq V hab hcd (dslope H) hI
  change ‖V.integral (fun v => U.integral (fun u => dslope H u v))‖ ≤ _
  rw [← hT.2, U.double_integral_eq_product V hab hcd (dslope H) hI]
  exact norm_integral_le_integral_norm _

private theorem leftCap_velocity_eq {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) {q : ℝ} (hq : q ∈ Ioo (-T-1) (-T)) :
    C.leftArc.velocity q = ((S (-T)).im : ℂ) * I := by
  have hMem : ∀ᶠ p in 𝓝 q, p ∈ Icc (-T-1) (-T) := Icc_mem_nhds hq.1 hq.2
  have hEq : C.leftArc.path =ᶠ[𝓝 q]
      (fun p => verticalLinePoint (S (-T)).re
        (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) p)) :=
    hMem.mono fun p hp => C.left_cap p hp
  have hAff : HasDerivAt (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T)) (S (-T)).im q := by
    have hFun : affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) =
        fun p => (S (-T)).im * (p + (T + 1)) := by
      funext p
      unfold affineIntervalParameter
      have hDen : (-T : ℝ) - (-T - 1) = 1 := by ring
      rw [hDen]
      ring
    rw [hFun]
    simpa only [id_eq,mul_one] using (((hasDerivAt_id q).add_const (T + 1)).const_mul (S (-T)).im)
  have hVert : HasDerivAt (fun p => verticalLinePoint (S (-T)).re
      (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) p)) (((S (-T)).im : ℂ) * I) q := by
    unfold verticalLinePoint
    simpa only [zero_add,Pi.add_def,Function.comp_def,Complex.ofRealCLM_apply] using (hasDerivAt_const q ((S (-T)).re : ℂ)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt q hAff).mul_const I)
  have hD : HasDerivWithinAt C.leftArc.path (((S (-T)).im : ℂ) * I) (Ioi q) q :=
    (hVert.hasDerivWithinAt).congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds)
      (C.left_cap q ⟨hq.1.le, hq.2.le⟩)
  have hArc := C.leftArc.hasDerivWithinAt_path q ⟨hq.1, hq.2.trans_le (neg_le_neg C.order)⟩
  exact UniqueDiffWithinAt.eq_deriv (Ioi q) (uniqueDiffWithinAt_Ioi q) hArc hD

private theorem tendsto_poly_exp_neg_sq_zero {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Tendsto (fun D : ℝ => (1 + D)^k * Real.exp (-D^2 / (16 * t))) atTop (𝓝 0) := by
  have hPow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) ((16 * t)⁻¹) (by positivity)
  have hScale : Tendsto (fun D : ℝ => (2 : ℝ)^k * (D^k * Real.exp (-(16 * t)⁻¹ * D))) atTop (𝓝 0) := by
    have h := hPow.const_mul ((2 : ℝ)^k)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with D _
    rw [Real.rpow_natCast]
  refine squeeze_zero' ?_ ?_ hScale
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with D hD
    exact mul_nonneg (pow_nonneg (by linarith only [hD]) _) (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
    have hBase : (1 + D)^k ≤ (2 : ℝ)^k * D^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith only [hD]) (by linarith only [hD]) k
    have hSq : D ≤ D^2 := by nlinarith only [hD]
    have hExp : Real.exp (-D^2 / (16 * t)) ≤ Real.exp (-(16 * t)⁻¹ * D) := by
      apply Real.exp_le_exp.mpr
      rw [show -D^2 / (16 * t) = -(16 * t)⁻¹ * D^2 by ring]
      exact mul_le_mul_of_nonpos_left hSq (by positivity |> fun h => neg_nonpos.mpr h)
    have hMul := mul_le_mul hBase hExp (Real.exp_nonneg _) (by positivity)
    exact hMul.trans_eq (by ring)

private theorem incoming_radial_deriv_poly_bound {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u v A P Cpoly T Dval q : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im -
      Real.pi * ((k : ℝ) + 1/2)| ≤ 1/4)
    (hP0 : 0 < P) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * p^2 / 2 : ℝ) : ℂ))
    (hD1 : 1 ≤ Dval) (hCpoly : 0 ≤ Cpoly)
    (hT2 : T^2 ≤ Cpoly * (4 * (1 + Dval)^2))
    (hTLin : T ≤ 2 * max 1 Cpoly * (1 + Dval))
    (hq : q ∈ Ioo (-T) (-dysonResidueRadialCutoff x u v P)) :
    let E := dysonGraphEdge t x u v
    let s := stieltjesSpectralPoint u v
    let Φ := finiteDysonPhase t E x
    let κ := ‖dysonSaddleHessian x u v‖
    let Brad := dysonPhasePairRadiusBase (m + 1) t E A (Φ s)
    ‖deriv S q‖ ≤
      4096 * Brad * (1 + P^2) * κ * max 1 Cpoly * (1 + κ * Cpoly / 2)^4 * (1 + Dval)^9 := by
  intro E s Φ κ Brad
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  obtain ⟨hr, hrPhase⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  set r := dysonResidueRadialCutoff x u v P
  have hBrad1 : 1 ≤ Brad := (dysonPhasePairRadiusBase_bounds (n := m + 1) (E := E) ht.le hA (Φ s)).1
  let p := -q
  have hpR : r < p := by dsimp only [p]; linarith only [hq.2]
  have hpT : p < T := by dsimp only [p]; linarith only [hq.1]
  have hp0 : 0 < p := hr.trans hpR
  let R : ℝ → ℂ := fun y => S (-y)
  have hR : Differentiable ℝ R := differentiable_negParameter S hS
  have hRP (y : ℝ) : Φ (R y) = Φ s + ((κ * y^2 / 2 : ℝ) : ℂ) := by
    simpa only [R, Φ, E, s, κ, neg_sq] using hPhase (-y)
  have hDerNeg : deriv S q = -deriv R p := by
    have h : deriv R p = -deriv S (-p) := deriv_negParameter S hS p
    rw [show -p = q from neg_neg q] at h
    rw [h, neg_neg]
  have hDerPos := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv hMass R hR
    (fun y => hUpper (-y)) hRP hp0
  let qp := κ * p^2 / 2
  have hqp0 : 0 < qp := by dsimp only [qp]; positivity
  have hqpLo : (P^2)⁻¹ ≤ qp := by
    rw [← hrPhase]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le hp0.le).mpr hpR.le) hκ.le) (by norm_num)
  have hqpHi : qp ≤ κ * T^2 / 2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hp0.le (hp0.trans hpT).le).mpr hpT.le) hκ.le) (by norm_num)
  have hInvQ : qp⁻¹ ≤ P^2 := by
    have h := inv_anti₀ (by positivity : 0 < (P^2)⁻¹) hqpLo
    simpa only [inv_inv] using h
  have hNormR : ‖R p‖ ≤ Brad + qp :=
    norm_steep_point_le_source_radius (σ := 1) x ht hA hX hqp0.le (by norm_num)
      (by simpa only [one_mul] using hRP p)
  have hGrad := dyson_steep_inverse_gradient_norm_le_radius_weight x ht hv hMass k hBand
    hqp0 (σ := 1) (by norm_num) hBrad1 (hUpper (-p)) (by simpa only [one_mul] using hRP p) hNormR
  have hNormDer : ‖deriv S q‖ ≤ κ * T * (8 * Brad * (1 + P^2) * (1 + κ * T^2 / 2)^4) := by
    rw [hDerNeg, norm_neg, hDerPos, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hκ.le hp0.le)]
    have hFac : κ * p ≤ κ * T := mul_le_mul_of_nonneg_left hpT.le hκ.le
    have hG' : 8 * Brad * (1 + qp⁻¹) * (1 + qp)^4 ≤ 8 * Brad * (1 + P^2) * (1 + κ * T^2 / 2)^4 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith only [hInvQ]) (by positivity)
      · exact pow_le_pow_left₀ (by positivity) (by linarith only [hqpHi]) 4
      · positivity
      · positivity
    exact mul_le_mul hFac (hGrad.trans hG') (norm_nonneg _) (mul_nonneg hκ.le (hp0.trans hpT).le)
  have hQBound : 1 + κ * T^2 / 2 ≤ (1 + κ * Cpoly / 2) * (4 * (1 + Dval)^2) := by
    have h1 : 1 ≤ 4 * (1 + Dval)^2 := by nlinarith only [hD1]
    have h2 : κ * T^2 / 2 ≤ (κ * Cpoly / 2) * (4 * (1 + Dval)^2) := by
      have h := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ κ / 2)
      linarith only [h]
    nlinarith only [h1, h2]
  have hQ4 : (1 + κ * T^2 / 2)^4 ≤ (1 + κ * Cpoly / 2)^4 * (4 * (1 + Dval)^2)^4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hQBound 4
  have hProdBound := mul_le_mul hTLin hQ4 (by positivity) (by positivity)
  have hScaleBound := mul_le_mul_of_nonneg_left hProdBound (by positivity : 0 ≤ κ * (8 * Brad * (1 + P^2)))
  refine hNormDer.trans ?_
  calc
    κ * T * (8 * Brad * (1 + P^2) * (1 + κ * T^2 / 2)^4)
      = κ * (8 * Brad * (1 + P^2)) * (T * (1 + κ * T^2 / 2)^4) := by ring
    _ ≤ κ * (8 * Brad * (1 + P^2)) * (2 * max 1 Cpoly * (1 + Dval) * ((1 + κ * Cpoly / 2)^4 * (4 * (1 + Dval)^2)^4)) := hScaleBound
    _ = 4096 * Brad * (1 + P^2) * κ * max 1 Cpoly * (1 + κ * Cpoly / 2)^4 * (1 + Dval)^9 := by ring

theorem DysonDescentGraphPhaseData.eventually_capped_left_self_pair_bound {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u v A P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v = t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im -
      Real.pi * ((k : ℝ) + 1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hZero : S 0 = stieltjesSpectralPoint u v) (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖ * p^2 / 2 : ℝ) : ℂ))
    (hOwn : ∀ p, (D.graph.path (S p).im).re < (S p).re ↔ 0 < p)
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot) :
    let r := dysonResidueRadialCutoff x u v P
    let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph
    ∀ᶠ T : ℝ in atTop,
      ∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
        ‖nativeReflectedDividedDifferencePair C.leftArc C.leftArc H‖ ≤
          (2 * 10^36 : ℝ) * (Real.log P)^6 := by
  intro r H
  let E := dysonGraphEdge t x u v
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t E x
  let κ := ‖dysonSaddleHessian x u v‖
  let ε := (P^2)⁻¹
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let Cg := ∫ y : ℝ, ‖D.graph.velocity y * deriv F (D.graph.path y)‖
  let Brad := dysonPhasePairRadiusBase (m + 1) t E A (Φ s)
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  obtain ⟨hr, hrPhase⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change κ * r^2 / 2 = ε at hrPhase
  have hCg0 : 0 ≤ Cg := integral_nonneg fun _ => norm_nonneg _
  have hBrad1 : 1 ≤ Brad := (dysonPhasePairRadiusBase_bounds (n := m + 1) (E := E) ht.le hA (Φ s)).1
  have hSelfShift : |E - E| ≤ (10000 * P^10)⁻¹ := by rw [sub_self, abs_zero]; positivity
  have hLP : 1 ≤ Real.log P :=
    (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP, Real.exp_one_lt_d9])
  have hLP6 : 1 ≤ (Real.log P)^6 := one_le_pow₀ hLP
  have hRad := D.eventually_incoming_radial_self_pair_bound k hBand hP hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwn hLeft
  have hMassF := dyson_descentGraph_count_capped_far_integrable_of_source x ht hv hv hMass hMass k k
    hBand hBand hP hN hT hInv hA hAP hX hE hE hSelfShift D S hS hSD hZero hUpper hPhase true E (Or.inl rfl) false
  have hMassT := dyson_descentGraph_count_capped_far_integrable_of_source x ht hv hv hMass hMass k k
    hBand hBand hP hN hT hInv hA hAP hX hE hE hSelfShift D S hS hSD hZero hUpper hPhase true E (Or.inl rfl) true
  obtain ⟨Cpoly, hCpoly, hAbsReal, hHeight, hPoly⟩ :=
    dyson_radial_endpoint_real_growth_controls_parameter x ht hv A hX S hS.continuous hUpper hPhase true
  simp only [↓reduceIte] at hAbsReal hHeight hPoly
  have hLT := hLeft.comp tendsto_neg_atTop_atBot
  let Dfn : ℝ → ℝ := fun T => |(S (-T)).re| / 2 - 1
  have hDTop : Tendsto Dfn atTop atTop :=
    (hAbsReal.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
  let Kvel : ℝ := 8192 * Brad * (1 + P^2) * κ * (max 1 Cpoly)^2 * (1 + κ * Cpoly / 2)^4
  have hKvel : 0 ≤ Kvel := by dsimp only [Kvel]; positivity
  have hDecayBB : Tendsto (fun T => 2 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t))) atTop (𝓝 0) := by
    have h0 := (tendsto_poly_exp_neg_sq_zero ht 0).comp hDTop
    simpa only [Function.comp_apply, pow_zero, one_mul, mul_zero] using h0.const_mul (2 * Cg)
  have hDecayBL : Tendsto (fun T => 4 * Cg * Kvel * ((1 + Dfn T)^10 * Real.exp (-Dfn T ^ 2 / (16 * t))))
      atTop (𝓝 0) := by
    have h10 := (tendsto_poly_exp_neg_sq_zero ht 10).comp hDTop
    simpa only [Function.comp_apply, mul_zero] using h10.const_mul (4 * Cg * Kvel)
  let Mmass : ℝ := (8 * 10^25 : ℝ) * (Real.log P)^4 + 1
  have hMmass : 0 ≤ Mmass := by dsimp only [Mmass]; positivity
  have hHeightMass : Tendsto (fun T => (S (-T)).im * (4 * Mmass)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hHeight.mul_const (4 * Mmass)
  have hHeightCap : Tendsto (fun T => (S (-T)).im * (S (-T)).im * (2 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t))))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (hHeight.mul hHeight).mul hDecayBB
  let Dmin : ℝ := max (A + 1) (max (2 * |E|) (max 4 (D.realBound + 1)))
  filter_upwards [hRad, hMassF, hMassT, hPoly, hDTop.eventually_ge_atTop (max 1 Dmin),
    hHeight.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4),
    hLT.eventually (eventually_lt_atBot (-(max A D.realBound + 2))),
    hHeightCap.eventually_lt_const (by norm_num : (0 : ℝ) < 1/16),
    hHeightMass.eventually_lt_const (by norm_num : (0 : ℝ) < 1/32),
    hDecayBL.eventually_lt_const (by norm_num : (0 : ℝ) < 1/32),
    eventually_gt_atTop (max 1 r)] with
      T hRadT hMF hMT hPolyT hDGe hSmallH hLeftFar hBBSmall hBLMass hBLStrip hTBig
  intro G C
  have hTr : r < T := (le_max_right 1 r).trans_lt hTBig
  have hT1 : 1 < T := (le_max_left 1 r).trans_lt hTBig
  have hCapOrd : -T - 1 ≤ -T := by linarith
  have hRadOrd : -T ≤ -r := neg_le_neg hTr.le
  have hFullOrd : -T - 1 ≤ -r := hCapOrd.trans hRadOrd
  have hD1 : 1 ≤ Dfn T := (le_max_left 1 Dmin).trans hDGe
  have hDMin : Dmin ≤ Dfn T := (le_max_right 1 Dmin).trans hDGe
  have hDA : A + 1 ≤ Dfn T := (le_max_left _ _).trans hDMin
  have hDE : 2 * |E| ≤ Dfn T := ((le_max_left _ _).trans (le_max_right _ _)).trans hDMin
  have hD4 : 4 ≤ Dfn T := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hDMin
  have hDB : D.realBound + 1 ≤ Dfn T := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hDMin
  have hUNeg : (S (-T)).re < 0 := by
    change (S (-T)).re < -(max A D.realBound + 2) at hLeftFar
    linarith only [hLeftFar, hA, le_max_left A D.realBound]
  have hURe : (S (-T)).re ≤ -Dfn T - 1 := by
    dsimp only [Dfn]
    rw [abs_of_neg hUNeg]
    linarith only [hUNeg]
  have hUAbs : |(S (-T)).re| = 2 * (1 + Dfn T) := by
    dsimp only [Dfn]; ring
  let c₀ := D.realBound + 1
  let Sopen : Set ℂ := {z : ℂ | z.re < (D.graph.path z.im).re ∧ z.re < c₀ ∧ (z.im ≠ 0 ∨ z.re < -A)}
  have hSopen : IsOpen Sopen :=
    (isOpen_lt Complex.continuous_re
      (Complex.continuous_re.comp (D.graph.continuous_path.comp Complex.continuous_im))).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_ne.preimage Complex.continuous_im).union (isOpen_lt Complex.continuous_re continuous_const)))
  have hHDiff : DifferentiableOn ℂ H Sopen := by
    have hF : Differentiable ℂ F := differentiable_gaussianInverseHeatIntegrand _ _ _
    have hNZ : ∀ z ∈ Sopen, F z ≠ 0 := by
      intro z hz
      apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
      intro i he
      rcases hz.2.2 with hIm | hRe
      · exact hIm (by rw [he]; simp only [Complex.ofReal_im])
      · have hxi := congrArg Complex.re he
        rw [Complex.ofReal_re] at hxi
        linarith only [hRe, hxi, hX i, neg_le_abs (x i)]
    have hQ : DifferentiableOn ℂ (fun z => I * dysonVerticalCountKernel x t E c₀ z) Sopen :=
      (differentiableOn_const I).mul ((hF.differentiableOn.inv hNZ).mul
        ((differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E c₀).mono
          (fun _ hz => hz.2.1)))
    exact hQ.congr fun z hz =>
      dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E c₀ D.graph
        D.bounded_re D.velocity_measurable D.velocity_bound hz.1 hz.2.1
  have hInOpen (q : ℝ) (hq : q ∈ Icc (-T-1) (-r)) : C.leftArc.path q ∈ Sopen := by
    have hSide := (C.left_data q hq).2.2
    have hG := (abs_le.mp (D.bounded_re (C.leftArc.path q).im)).2
    have hReC : (C.leftArc.path q).re < c₀ := by dsimp only [c₀]; linarith only [hSide, hG]
    refine ⟨hSide, hReC, ?_⟩
    by_cases hqT : q ≤ -T
    · right
      rw [C.left_cap q ⟨hq.1, hqT⟩, verticalLinePoint_re]
      change (S (-T)).re < -(max A D.realBound + 2) at hLeftFar
      linarith only [hLeftFar, le_max_left A D.realBound]
    · left
      rw [C.left_radial q ⟨(lt_of_not_ge hqT).le, hq.2⟩]
      exact (hUpper q).ne'
  have hUSub : C.leftArc.path '' Icc (-T-1) (-r) ⊆ Sopen := by
    rintro z ⟨q, hq, rfl⟩; exact hInOpen q hq
  have hUCSub : C.leftArc.conjugate.path '' Icc (-T-1) (-r) ⊆ Sopen := by
    rintro z ⟨q, hq, rfl⟩
    have hM := hInOpen q hq
    refine ⟨?_, ?_, ?_⟩
    · change (conj (C.leftArc.path q)).re < (D.graph.path (conj (C.leftArc.path q)).im).re
      simpa only [Complex.conj_re, Complex.conj_im, D.reflection] using hM.1
    · change (conj (C.leftArc.path q)).re < c₀
      simpa only [Complex.conj_re] using hM.2.1
    · rcases hM.2.2 with hIm | hRe
      · left; change -(C.leftArc.path q).im ≠ 0; exact neg_ne_zero.mpr hIm
      · right; change (conj (C.leftArc.path q)).re < -A; simpa only [Complex.conj_re] using hRe
  let B := C.leftArc.subarc le_rfl hCapOrd hRadOrd
  let L := C.leftArc.subarc hCapOrd hRadOrd le_rfl
  let Lrad := c1DysonContourArc S hS hSD (-T) (-r)
  have hSplit := nativeReflectedDividedDifferencePair_split_at hCapOrd hRadOrd C.leftArc hSopen hHDiff hUSub hUCSub
  change nativeReflectedDividedDifferencePair C.leftArc C.leftArc H =
    nativeReflectedDividedDifferencePair B B H + 2 * nativeReflectedDividedDifferencePair B L H +
      nativeReflectedDividedDifferencePair L L H at hSplit
  have hLPath : EqOn L.path Lrad.path (Icc (-T) (-r)) := fun q hq => C.left_radial q hq
  have hLL : nativeReflectedDividedDifferencePair L L H = nativeReflectedDividedDifferencePair Lrad Lrad H := by
    have hI₁ (f : ℂ → ℂ) : L.integral f = Lrad.integral f := Lrad.integral_eq_of_path_eqOn hRadOrd L hLPath f
    have hI₂ (f : ℂ → ℂ) : L.conjugate.integral f = Lrad.conjugate.integral f :=
      Lrad.conjugate.integral_eq_of_path_eqOn hRadOrd L.conjugate (fun q hq => congrArg conj (hLPath hq)) f
    unfold nativeReflectedDividedDifferencePair nativeDividedDifferencePair
    simp_rw [hI₁, hI₂]
  have hProdFull (e f : Bool) :=
    (if e then C.leftArc.conjugate else C.leftArc).integrable_dividedDifference_product_on_open
      hFullOrd (if f then C.leftArc.conjugate else C.leftArc) hSopen hHDiff
      (by cases e <;> assumption) (by cases f <;> assumption)
  have hCapBound (e f : Bool) :
      ‖nativeDividedDifferencePair (if e then B.conjugate else B) (if f then B.conjugate else B) H‖ ≤ 1/16 := by
    have hI : Integrable (dysonNativeProductKernel (if e then B.conjugate else B)
        (if f then B.conjugate else B) (dslope H))
        ((volume.restrict (Ioc (-T-1) (-T))).prod (volume.restrict (Ioc (-T-1) (-T)))) := by
      have hP := hProdFull e f
      rw [Measure.prod_restrict] at hP ⊢
      have hSub := IntegrableOn.mono_set hP (Set.prod_mono (Ioc_subset_Ioc_right hRadOrd) (Ioc_subset_Ioc_right hRadOrd))
      cases e <;> cases f <;> exact hSub
    refine (norm_nativeDividedDifferencePair_le_of_integrable hCapOrd hCapOrd _ _ H hI).trans ?_
    let Cconst : ℝ := (S (-T)).im * (S (-T)).im * (2 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t)))
    have hAE : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (-T-1) (-T))).prod (volume.restrict (Ioc (-T-1) (-T)))),
        ‖dysonNativeProductKernel (if e then B.conjugate else B) (if f then B.conjugate else B) (dslope H) p‖ ≤ Cconst := by
      rw [Measure.prod_restrict]
      have hIoo : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume).restrict (Ioc (-T-1) (-T) ×ˢ Ioc (-T-1) (-T)),
          p ∈ Ioo (-T-1) (-T) ×ˢ Ioo (-T-1) (-T) := by
        rw [Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc).symm]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hIoo] with p hp
      have hVel₁ : ‖(if e then B.conjugate else B).velocity p.1‖ = (S (-T)).im := by
        have hv := leftCap_velocity_eq C hp.1
        cases e <;> simp only [Bool.false_eq_true, if_false, if_true, B, DysonContourArc.conjugate,
          DysonContourArc.subarc_velocity, hv, Complex.norm_conj, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hUpper (-T)).le, Complex.norm_I, mul_one]
      have hVel₂ : ‖(if f then B.conjugate else B).velocity p.2‖ = (S (-T)).im := by
        have hv := leftCap_velocity_eq C hp.2
        cases f <;> simp only [Bool.false_eq_true, if_false, if_true, B, DysonContourArc.conjugate,
          DysonContourArc.subarc_velocity, hv, Complex.norm_conj, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hUpper (-T)).le, Complex.norm_I, mul_one]
      have hStripPt (q : ℝ) (hq : q ∈ Ioo (-T-1) (-T)) (b : Bool) :
          ((if b then B.conjugate else B).path q).re ≤ -Dfn T - 1 ∧
          |((if b then B.conjugate else B).path q).im| ≤ 1/2 := by
        have hP := C.left_cap q ⟨hq.1.le, hq.2.le⟩
        have hRange := affineIntervalParameter_mapsTo (hUpper (-T)).le (by linarith) ⟨hq.1.le, hq.2.le⟩
        cases b
        · change (C.leftArc.path q).re ≤ -Dfn T - 1 ∧ |(C.leftArc.path q).im| ≤ 1/2
          rw [hP, verticalLinePoint_re, verticalLinePoint_im, abs_of_nonneg hRange.1]
          exact ⟨hURe, hRange.2.trans (by linarith only [hSmallH])⟩
        · change (conj (C.leftArc.path q)).re ≤ -Dfn T - 1 ∧ |(conj (C.leftArc.path q)).im| ≤ 1/2
          rw [Complex.conj_re, Complex.conj_im, abs_neg, hP, verticalLinePoint_re, verticalLinePoint_im,
            abs_of_nonneg hRange.1]
          exact ⟨hURe, hRange.2.trans (by linarith only [hSmallH])⟩
      have hSlope := norm_dslope_dyson_graph_count_le_far_left_gaussian x ht E A (Dfn T)
        hX hDA hDE hD4 D.graph D.bounded_re D.velocity_measurable D.velocity_bound hDB
        (hStripPt p.1 hp.1 e) (hStripPt p.2 hp.2 f)
      dsimp only [dysonNativeProductKernel]
      rw [norm_mul, norm_mul, hVel₁, hVel₂]
      exact (mul_le_mul_of_nonneg_left hSlope (mul_nonneg (hUpper (-T)).le (hUpper (-T)).le))
    have hIntLe := integral_mono_ae hI.norm (integrable_const Cconst) hAE
    rw [integral_const, smul_eq_mul] at hIntLe
    have hMeas : (((volume.restrict (Ioc (-T-1) (-T))).prod (volume.restrict (Ioc (-T-1) (-T)))).real univ) = 1 := by
      rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
      simp only [Measure.restrict_apply_univ, Real.volume_Ioc,
        show (-T : ℝ) - (-T - 1) = 1 by ring, ENNReal.ofReal_one, mul_one, ENNReal.toReal_one]
    rw [hMeas, one_mul] at hIntLe
    exact hIntLe.trans hBBSmall.le
  have hD0 : 0 ≤ 1 + Dfn T := by linarith only [hD1]
  have hM1Top : 1 ≤ max 1 Cpoly := le_max_left 1 Cpoly
  have hM0Top : 0 < 2 * max 1 Cpoly := by linarith only [hM1Top]
  have hKhalf0 : 0 ≤ Kvel / (2 * max 1 Cpoly) * (1 + Dfn T)^9 :=
    mul_nonneg (div_nonneg hKvel hM0Top.le) (pow_nonneg hD0 9)
  have hT2Top : T^2 ≤ Cpoly * (4 * (1 + Dfn T)^2) := by
    have h := hPolyT; rw [hUAbs] at h; exact h.trans_eq (by ring)
  have hTLinTop : T ≤ 2 * max 1 Cpoly * (1 + Dfn T) := by
    have hC1 : Cpoly ≤ (max 1 Cpoly)^2 := by
      have hMC : Cpoly ≤ max 1 Cpoly := le_max_right 1 Cpoly
      nlinarith only [hM1Top, hMC]
    have hSq : T^2 ≤ (2 * max 1 Cpoly * (1 + Dfn T))^2 := by
      calc
        T^2 ≤ Cpoly * (4 * (1 + Dfn T)^2) := hT2Top
        _ ≤ (max 1 Cpoly)^2 * (4 * (1 + Dfn T)^2) :=
          mul_le_mul_of_nonneg_right hC1 (mul_nonneg (by norm_num) (sq_nonneg _))
        _ = _ := by ring
    exact le_of_sq_le_sq hSq (mul_nonneg hM0Top.le hD0)
  have hBLBound (e f : Bool) :
      ‖nativeDividedDifferencePair (if e then B.conjugate else B) (if f then L.conjugate else L) H‖ ≤ 1/16 := by
    have hI : Integrable (dysonNativeProductKernel (if e then B.conjugate else B)
        (if f then L.conjugate else L) (dslope H))
        ((volume.restrict (Ioc (-T-1) (-T))).prod (volume.restrict (Ioc (-T) (-r)))) := by
      have hP := hProdFull e f
      rw [Measure.prod_restrict] at hP ⊢
      have hSub := IntegrableOn.mono_set hP (Set.prod_mono (Ioc_subset_Ioc_right hRadOrd) (Ioc_subset_Ioc_left hCapOrd))
      cases e <;> cases f <;> exact hSub
    refine (norm_nativeDividedDifferencePair_le_of_integrable hCapOrd hRadOrd _ _ H hI).trans ?_
    have hMassUse : IntervalIntegrable (cappedFarSignedKernel C true f H) volume (-T-1) (-r) ∧
        (∫ q in (-T-1)..(-r), ‖cappedFarSignedKernel C true f H q‖) ≤ Mmass := by
      cases f
      · simpa only [↓reduceIte, Mmass] using hMF G D.graph C
      · simpa only [↓reduceIte, Mmass] using hMT G D.graph C
    have hMassIoc : IntegrableOn (fun q => ‖cappedFarSignedKernel C true f H q‖) (Ioc (-T) (-r)) volume := by
      have hFull := (intervalIntegrable_iff_integrableOn_Ioc_of_le hFullOrd).mp hMassUse.1.norm
      exact hFull.mono_set (Ioc_subset_Ioc_left hCapOrd)
    have hMassIocB : (∫ q in Ioc (-T) (-r), ‖cappedFarSignedKernel C true f H q‖) ≤ Mmass := by
      have hFull := (intervalIntegrable_iff_integrableOn_Ioc_of_le hFullOrd).mp hMassUse.1.norm
      have hSub := setIntegral_mono_set hFull (ae_of_all _ fun _ => norm_nonneg _)
        (ae_of_all volume fun _ hmem => Ioc_subset_Ioc_left hCapOrd hmem)
      rw [← intervalIntegral.integral_of_le hFullOrd] at hSub
      exact hSub.trans hMassUse.2
    let Mq : ℝ → ℝ := fun q => (S (-T)).im * (4 * ‖cappedFarSignedKernel C true f H q‖ +
      4 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t)) * (Kvel / (2 * max 1 Cpoly) * (1 + Dfn T)^9))
    have hVelHalf (q : ℝ) (hq : q ∈ Ioo (-T) (-r)) :
        ‖deriv S q‖ ≤ (Kvel / (2 * max 1 Cpoly)) * (1 + Dfn T)^9 := by
      have hKeq : Kvel / (2 * max 1 Cpoly) =
          4096 * Brad * (1 + P^2) * κ * max 1 Cpoly * (1 + κ * Cpoly / 2)^4 := by
        dsimp only [Kvel]
        field_simp [(zero_lt_one.trans_le hM1Top).ne']
        ring
      rw [hKeq]
      exact incoming_radial_deriv_poly_bound ht hv hMass k hBand hP0 hA hX S hS hUpper hPhase
        hD1 hCpoly.le hT2Top hTLinTop hq
    have hAE : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (-T-1) (-T))).prod (volume.restrict (Ioc (-T) (-r)))),
        ‖dysonNativeProductKernel (if e then B.conjugate else B) (if f then L.conjugate else L) (dslope H) p‖ ≤ Mq p.2 := by
      rw [Measure.prod_restrict]
      have hIoo : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume).restrict (Ioc (-T-1) (-T) ×ˢ Ioc (-T) (-r)),
          p ∈ Ioo (-T-1) (-T) ×ˢ Ioo (-T) (-r) := by
        rw [Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc).symm]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hIoo] with p hp
      have hVelB : ‖(if e then B.conjugate else B).velocity p.1‖ = (S (-T)).im := by
        have hv := leftCap_velocity_eq C hp.1
        cases e <;> simp only [Bool.false_eq_true, if_false, if_true, B, DysonContourArc.conjugate,
          DysonContourArc.subarc_velocity, hv, Complex.norm_conj, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hUpper (-T)).le, Complex.norm_I, mul_one]
      have hVelL : (if f then L.conjugate else L).velocity p.2 = dysonConjugateIf f (deriv S p.2) := by
        have hEqV : C.leftArc.velocity p.2 = deriv S p.2 := Lrad.velocity_eq_of_path_eqOn L hLPath hp.2
        cases f <;> simp only [Bool.false_eq_true, if_false, if_true, L, DysonContourArc.conjugate,
          DysonContourArc.subarc_velocity, dysonConjugateIf, hEqV]
      have hPathL : (if f then L.conjugate else L).path p.2 = dysonConjugateIf f (S p.2) := by
        have hEqP := C.left_radial p.2 ⟨hp.2.1.le, hp.2.2.le⟩
        cases f <;> simp only [L, DysonContourArc.conjugate, DysonContourArc.subarc_path,
          dysonConjugateIf, Bool.false_eq_true, if_false, if_true, hEqP]
      have hCapEq : cappedFarSignedKernel C true f H p.2 =
          (if f then L.conjugate else L).velocity p.2 * H ((if f then L.conjugate else L).path p.2) := by
        cases f <;> rfl
      have hZStrip : ((if e then B.conjugate else B).path p.1).re ≤ -Dfn T - 1 ∧
          |((if e then B.conjugate else B).path p.1).im| ≤ 1/4 := by
        have hP := C.left_cap p.1 ⟨hp.1.1.le, hp.1.2.le⟩
        have hRange := affineIntervalParameter_mapsTo (hUpper (-T)).le (by linarith) ⟨hp.1.1.le, hp.1.2.le⟩
        cases e
        · change (C.leftArc.path p.1).re ≤ -Dfn T - 1 ∧ |(C.leftArc.path p.1).im| ≤ 1/4
          rw [hP, verticalLinePoint_re, verticalLinePoint_im, abs_of_nonneg hRange.1]
          exact ⟨hURe, hRange.2.trans hSmallH.le⟩
        · change (conj (C.leftArc.path p.1)).re ≤ -Dfn T - 1 ∧ |(conj (C.leftArc.path p.1)).im| ≤ 1/4
          rw [Complex.conj_re, Complex.conj_im, abs_neg, hP, verticalLinePoint_re, verticalLinePoint_im,
            abs_of_nonneg hRange.1]
          exact ⟨hURe, hRange.2.trans hSmallH.le⟩
      have hZRe : ((if e then B.conjugate else B).path p.1).re = (S (-T)).re := by
        have hP := C.left_cap p.1 ⟨hp.1.1.le, hp.1.2.le⟩
        cases e <;> simp only [Bool.false_eq_true, if_false, if_true, B, DysonContourArc.conjugate,
          DysonContourArc.subarc_path, Complex.conj_re, hP, verticalLinePoint_re]
      let z := (if e then B.conjugate else B).path p.1
      let w := (if f then L.conjugate else L).path p.2
      have hWRe : w.re = (S p.2).re := by
        rw [show w = dysonConjugateIf f (S p.2) from hPathL, re_dysonConjugateIf]
      have hWIm : |w.im| = (S p.2).im := by
        rw [show w = dysonConjugateIf f (S p.2) from hPathL]
        cases f
        · exact abs_of_pos (hUpper p.2)
        · simp only [dysonConjugateIf, if_true, Complex.conj_im, abs_neg, abs_of_pos (hUpper p.2)]
      have hSlopeBound : ‖(if f then L.conjugate else L).velocity p.2 * dslope H z w‖ ≤
          4 * ‖cappedFarSignedKernel C true f H p.2‖ +
          4 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t)) * (Kvel / (2 * max 1 Cpoly) * (1 + Dfn T)^9) := by
        by_cases hIn : (S p.2).re ≤ -Dfn T - 1 ∧ (S p.2).im ≤ 1/2
        · have hSlope := norm_dslope_dyson_graph_count_le_far_left_gaussian x ht E A (Dfn T)
            hX hDA hDE hD4 D.graph D.bounded_re D.velocity_measurable D.velocity_bound hDB
            ⟨hZStrip.1, hZStrip.2.trans (by norm_num)⟩ ⟨by rw [hWRe]; exact hIn.1, by rw [hWIm]; exact hIn.2⟩
          rw [norm_mul, hVelL, norm_dysonConjugateIf]
          have hV := hVelHalf p.2 hp.2
          have hMul := mul_le_mul hV hSlope (norm_nonneg _) hKhalf0
          have hExtra : 0 ≤ 4 * ‖cappedFarSignedKernel C true f H p.2‖ :=
            mul_nonneg (by norm_num) (norm_nonneg _)
          have hPosS : 0 ≤ Cg * Real.exp (-Dfn T ^ 2 / (16 * t)) * (Kvel / (2 * max 1 Cpoly) * (1 + Dfn T)^9) :=
            mul_nonneg (mul_nonneg hCg0 (Real.exp_nonneg _)) hKhalf0
          linarith only [hMul, hExtra, hPosS]
        · have hDist : (1 / 4 : ℝ) ≤ ‖w - z‖ := by
            by_cases hReCase : -Dfn T - 1 < (S p.2).re
            · have hSub : (1 / 4 : ℝ) ≤ w.re - z.re := by
                rw [hWRe, hZRe]
                dsimp only [Dfn] at hReCase hD1
                rw [abs_of_neg hUNeg] at hReCase hD1
                linarith only [hReCase, hD1]
              exact hSub.trans ((le_abs_self _).trans (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - z)))
            · have hImCase : 1/2 < (S p.2).im := lt_of_not_ge fun hle => hIn ⟨le_of_not_gt hReCase, hle⟩
              have hTri : |w.im| - |z.im| ≤ |w.im - z.im| := abs_sub_abs_le_abs_sub w.im z.im
              have hSub : (1 / 4 : ℝ) ≤ |w.im - z.im| := by
                rw [hWIm] at hTri
                linarith only [hImCase, hZStrip.2, hTri]
              exact hSub.trans (by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w - z))
          have hNe : w ≠ z := fun he => by rw [he, sub_self, norm_zero] at hDist; linarith only [hDist]
          have hDslope : ‖dslope H z w‖ ≤ 4 * (‖H w‖ + ‖H z‖) := by
            rw [dslope_of_ne _ hNe, slope_def_field, norm_div]
            have hInvD : (‖w - z‖)⁻¹ ≤ 4 :=
              (inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hDist) (by norm_num)).mpr (by linarith only [hDist])
            rw [div_eq_mul_inv]
            exact ((mul_le_mul_of_nonneg_left hInvD (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by norm_num))).trans_eq (by ring)
          have hHZ : ‖H z‖ ≤ Cg * Real.exp (-Dfn T ^ 2 / (16 * t)) := by
            have hUabsGe : Dfn T ≤ |(S (-T)).re| := by rw [hUAbs]; linarith only [hD1]
            have hGap1 : 1 ≤ |(S (-T)).re| - D.realBound := by linarith only [hUabsGe, hDB]
            have hP := C.left_cap p.1 ⟨hp.1.1.le, hp.1.2.le⟩
            have hRange := affineIntervalParameter_mapsTo (hUpper (-T)).le (by linarith) ⟨hp.1.1.le, hp.1.2.le⟩
            have hSt := norm_dyson_graph_count_reflected_far_strip_le_gaussian x ht E (S (-T)).re A
              (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) p.1) hX
              (hDA.trans hUabsGe) (hDE.trans hUabsGe) (hD4.trans hUabsGe)
              (by rw [abs_of_nonneg hRange.1]; linarith only [hRange.2, hSmallH])
              D.graph D.bounded_re D.velocity_measurable D.velocity_bound (by linarith only [hGap1]) e
            have hZEq : z = dysonConjugateIf e (verticalLinePoint (S (-T)).re
                (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) p.1)) := by
              cases e <;> simp only [z, B, DysonContourArc.conjugate, DysonContourArc.subarc_path,
                dysonConjugateIf, Bool.false_eq_true, if_false, if_true, hP]
            rw [norm_mul, norm_dysonConjugateIf, Complex.norm_I, one_mul, ← hZEq] at hSt
            have hSq : (Dfn T)^2 ≤ (S (-T)).re ^ 2 := by
              rw [← sq_abs ((S (-T)).re)]
              exact (sq_le_sq₀ (by linarith only [hD1]) (abs_nonneg _)).mpr hUabsGe
            have hExp := Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (neg_le_neg hSq) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) ht.le))
            exact (hSt.trans (div_le_self (mul_nonneg hCg0 (Real.exp_nonneg _)) hGap1)).trans
              (mul_le_mul_of_nonneg_left hExp hCg0)
          rw [norm_mul]
          have hCapNorm : ‖(if f then L.conjugate else L).velocity p.2‖ * ‖H w‖ =
              ‖cappedFarSignedKernel C true f H p.2‖ := by
            dsimp only [w]
            rw [← norm_mul, ← hCapEq]
          have h1 := mul_le_mul_of_nonneg_left hDslope (norm_nonneg ((if f then L.conjugate else L).velocity p.2))
          rw [mul_add, mul_add, mul_left_comm _ 4, hCapNorm] at h1
          have h2 : ‖(if f then L.conjugate else L).velocity p.2‖ * (4 * ‖H z‖) ≤
              4 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t)) * (Kvel / (2 * max 1 Cpoly) * (1 + Dfn T)^9) := by
            rw [hVelL, norm_dysonConjugateIf]
            have hM := mul_le_mul (hVelHalf p.2 hp.2) (mul_le_mul_of_nonneg_left hHZ (by norm_num : (0 : ℝ) ≤ 4))
              (mul_nonneg (by norm_num) (norm_nonneg _)) hKhalf0
            exact hM.trans_eq (by ring)
          linarith only [h1, h2]
      dsimp only [dysonNativeProductKernel]
      rw [mul_assoc, norm_mul, hVelB]
      exact mul_le_mul_of_nonneg_left hSlopeBound (hUpper (-T)).le
    have hMqI : Integrable (fun p : ℝ × ℝ => Mq p.2)
        ((volume.restrict (Ioc (-T-1) (-T))).prod (volume.restrict (Ioc (-T) (-r)))) := by
      have h1 : Integrable Mq (volume.restrict (Ioc (-T) (-r))) :=
        ((hMassIoc.const_mul 4).add (integrable_const _)).const_mul _
      exact h1.comp_snd (volume.restrict (Ioc (-T-1) (-T)))
    have hIntLe := integral_mono_ae hI.norm hMqI hAE
    have hProdInt : (∫ p : ℝ × ℝ, Mq p.2 ∂((volume.restrict (Ioc (-T-1) (-T))).prod (volume.restrict (Ioc (-T) (-r))))) =
        ∫ q in Ioc (-T) (-r), Mq q := by
      rw [integral_prod_symm _ hMqI]
      simp_rw [integral_const, smul_eq_mul]
      have hM1 : (volume.restrict (Ioc (-T-1) (-T))).real univ = 1 := by
        simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          show (-T : ℝ) - (-T - 1) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one]
      simp_rw [hM1, one_mul]
    rw [hProdInt] at hIntLe
    have hEvalMq : (∫ q in Ioc (-T) (-r), Mq q) =
        (S (-T)).im * (4 * (∫ q in Ioc (-T) (-r), ‖cappedFarSignedKernel C true f H q‖) +
          ((-r) - (-T)) * (4 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t)) * (Kvel / (2 * max 1 Cpoly) * (1 + Dfn T)^9))) := by
      dsimp only [Mq]
      rw [integral_const_mul,
        integral_add (f := fun q => 4 * ‖cappedFarSignedKernel C true f H q‖) (hMassIoc.const_mul 4) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul]
      have hLen : (volume.restrict (Ioc (-T) (-r))).real univ = (-r) - (-T) := by
        simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith only [hTr] : 0 ≤ (-r) - (-T))]
      rw [hLen]
    rw [hEvalMq] at hIntLe
    have hLenLe : (-r) - (-T) ≤ 2 * max 1 Cpoly * (1 + Dfn T) := by linarith only [hr, hTLinTop]
    have hStripTerm : ((-r) - (-T)) * (4 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t)) *
        (Kvel / (2 * max 1 Cpoly) * (1 + Dfn T)^9)) ≤
        4 * Cg * Kvel * ((1 + Dfn T)^10 * Real.exp (-Dfn T ^ 2 / (16 * t))) := by
      have hMul := mul_le_mul_of_nonneg_right hLenLe
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCg0)
          (Real.exp_nonneg (-Dfn T ^ 2 / (16 * t)))) hKhalf0)
      refine hMul.trans_eq ?_
      have hCancel : (2 * max 1 Cpoly) * (Kvel / (2 * max 1 Cpoly)) = Kvel :=
        mul_div_cancel₀ Kvel hM0Top.ne'
      calc
        _ = ((2 * max 1 Cpoly) * (Kvel / (2 * max 1 Cpoly))) * (4 * Cg * (1 + Dfn T) * (1 + Dfn T)^9 * Real.exp (-Dfn T ^ 2 / (16 * t))) := by ring
        _ = Kvel * (4 * Cg * (1 + Dfn T) * (1 + Dfn T)^9 * Real.exp (-Dfn T ^ 2 / (16 * t))) := by rw [hCancel]
        _ = _ := by ring
    have hTerm1 : (S (-T)).im * (4 * (∫ q in Ioc (-T) (-r), ‖cappedFarSignedKernel C true f H q‖)) ≤ 1/32 := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMassIocB (by norm_num : (0 : ℝ) ≤ 4))
        (hUpper (-T)).le
      exact h.trans hBLMass.le
    have hTerm2 : (S (-T)).im * (((-r) - (-T)) * (4 * Cg * Real.exp (-Dfn T ^ 2 / (16 * t)) *
        (Kvel / (2 * max 1 Cpoly) * (1 + Dfn T)^9))) ≤ 1/32 := by
      have h1 := mul_le_mul_of_nonneg_left (hStripTerm.trans hBLStrip.le) (hUpper (-T)).le
      nlinarith only [h1, hSmallH, hUpper (-T)]
    refine hIntLe.trans ?_
    rw [mul_add]
    linarith only [hTerm1, hTerm2]
  have hBB : ‖nativeReflectedDividedDifferencePair B B H‖ ≤ 1/4 := by
    unfold nativeReflectedDividedDifferencePair
    refine ((norm_add_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)).trans ?_
    have h00 := hCapBound false false; have h01 := hCapBound false true
    have h10 := hCapBound true false; have h11 := hCapBound true true
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    linarith only [h00, h01, h10, h11]
  have hBL : ‖nativeReflectedDividedDifferencePair B L H‖ ≤ 1/4 := by
    unfold nativeReflectedDividedDifferencePair
    refine ((norm_add_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)).trans ?_
    have h00 := hBLBound false false; have h01 := hBLBound false true
    have h10 := hBLBound true false; have h11 := hBLBound true true
    simp only [Bool.false_eq_true, if_false, if_true] at h00 h01 h10 h11
    linarith only [h00, h01, h10, h11]
  have hRadB : ‖nativeReflectedDividedDifferencePair Lrad Lrad H‖ ≤ (10^36 : ℝ) * (Real.log P)^6 := hRadT G C
  rw [hSplit, hLL]
  have hDouble : ‖(2 : ℂ) * nativeReflectedDividedDifferencePair B L H‖ ≤ 1/2 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith only [hBL]
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  nlinarith only [hBB, hDouble, hRadB, hLP6]

end
end AggarwalHuang
