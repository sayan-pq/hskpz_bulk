module

public import HalfSpaceKPZ.Polymer.BrownianMelonRectanglePath
public import HalfSpaceKPZ.Polymer.AiryTopOscillationTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Growing-window control of the restored Brownian rectangle -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private def pathDeviationBox (n : ℕ) (d B : ℝ) : Set C(ℝ,ℝ) :=
  {g | ∃ y ∈ Icc (-(n:ℝ)) n, B ≤ |g y-d*y|}

private theorem isClosed_pathDeviationBox (n : ℕ) (d B : ℝ) :
    IsClosed (pathDeviationBox n d B) := by
  let E := Icc (-(n:ℝ)) n
  let _ : CompactSpace E := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (E × C(ℝ,ℝ)) := {p | B ≤ |p.2 p.1.val-d*p.1.val|}
  have hS : Prod.snd '' S = pathDeviationBox n d B := by
    ext g
    constructor
    · rintro ⟨⟨y,f⟩,hf,rfl⟩
      exact ⟨y.val,y.property,hf⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨(⟨y,hy⟩,g),h,rfl⟩
  rw [← hS]
  apply isClosedMap_snd_of_compactSpace
  have cy : Continuous (fun p : E × C(ℝ,ℝ) ↦ p.1.val) := continuous_subtypeVal.comp continuous_fst
  exact isClosed_le continuous_const
    ((continuous_eval.comp (continuous_snd.prodMk cy)).sub (cy.const_mul d)).abs

/-- The restored endpoint increments on a growing symmetric window have
sublinear deviation from their deterministic slope, in the iterated
dimension-then-window limit. The displayed bound is the sum of two
exponential height tails and the eighth-moment oscillation tail. -/
theorem exists_limsup_measure_restoredBrownianRectangle_deviation_le
    {x' : ℝ} (hx' : 0 ≤ x') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ), 0 < n → x' ≤ (n:ℝ) → ∀ η : ℝ, 0 < η →
      let b := η*n/8
      atTop.limsup (fun k ↦ (standardAiryEdgeBrownianMelonLaw k).toMeasure
        {f | ∃ y ∈ Icc (-(n:ℝ)) n, η*n ≤
          |restoredRectangleEndpointCenter (standardBrownianRectangleEndpointPath x' k f) y-2*x'*y|}) ≤
        ENNReal.ofReal (((4*n+1:ℕ):ℝ) *
          (exp (airyDiagonalExponentialIntegral-b)+exp (-(airyKernel 0 0/2)*b)+D/b^8)) := by
  obtain ⟨D,hD,hTail⟩ := exists_airyTop_growingWindow_tail_bound
  refine ⟨D,hD,?_⟩
  intro n hn hxn η hη b
  let S := pathDeviationBox n (2*x') (η*n)
  let G (k : ℕ) := standardBrownianRectangleEndpointPath x' k
  let R := restoredRectangleEndpointCenter
  let H := shiftedTopPath x'
  let F := parabolicAiryRankedPathShift
  let μ := airyRankedContinuousPathLaw
  have hS : IsClosed S := isClosed_pathDeviationBox ..
  have mG (k : ℕ) : Measurable (G k) := (continuous_standardBrownianRectangleEndpointPath x' k).measurable
  have mR : Measurable R := continuous_restoredRectangleEndpointCenter.measurable
  have mH : Measurable H := (continuous_shiftedTopPath _).measurable
  have mF : Measurable F := measurable_parabolicAiryRankedPathShift
  have hLimit := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (tendsto_restoredBrownianRectangleEndpointPathLaw x' hx') hS
  have hL (k : ℕ) : (((standardAiryEdgeBrownianMelonLaw k).map (G k)).map R).toMeasure S =
      (standardAiryEdgeBrownianMelonLaw k).toMeasure
        {f | ∃ y ∈ Icc (-(n:ℝ)) n, η*n ≤ |R (G k f) y-2*x'*y|} := by
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_apply mR hS.measurableSet, Measure.map_apply (mG k) (mR hS.measurableSet)]
    rfl
  change atTop.limsup (fun k ↦ (((standardAiryEdgeBrownianMelonLaw k).map (G k)).map R).toMeasure S) ≤ _ at hLimit
  simp_rw [hL] at hLimit
  refine hLimit.trans ?_
  change (((parabolicAiryRankedPathLaw.toProbabilityMeasure.map H).map R).toMeasure S) ≤ _
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  change (Measure.map R (Measure.map H parabolicAiryRankedPathLaw)) S ≤ _
  rw [parabolicAiryRankedPathLaw_eq_map,
    Measure.map_apply mR hS.measurableSet, Measure.map_apply mH (mR hS.measurableSet),
    Measure.map_apply mF (mH (mR hS.measurableSet))]
  have hSub : F ⁻¹' (H ⁻¹' (R ⁻¹' S)) ⊆ {f | ∃ w ∈ Icc (-((2*n:ℕ):ℝ)) ((2*n:ℕ):ℝ),
      2*b < |f 0 w|} := by
    intro f hf
    obtain ⟨y,hy,hle⟩ := (show R (H (F f)) ∈ S from hf)
    change η*n ≤ |restoredRectangleEndpointCenter (shiftedTopPath x' (parabolicAiryRankedPathShift f)) y-2*x'*y| at hle
    rw [restoredRectangleEndpointCenter_shiftedTopPath_apply, add_sub_cancel_right,
      parabolicAiryRankedPathShift_apply, parabolicAiryRankedPathShift_apply,
      sub_add_cancel, sub_add_cancel] at hle
    have hA : y-x' ∈ Icc (-((2*n:ℕ):ℝ)) ((2*n:ℕ):ℝ) := by
      have hy₁ := hy.1
      have hy₂ := hy.2
      constructor <;> push_cast <;> linarith only [hy₁,hy₂,hx',hxn]
    have hB : -x' ∈ Icc (-((2*n:ℕ):ℝ)) ((2*n:ℕ):ℝ) := by
      have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
      constructor <;> push_cast <;> linarith only [hx',hxn,hn']
    change ∃ w ∈ Icc (-((2*n:ℕ):ℝ)) ((2*n:ℕ):ℝ), 2*b < |f 0 w|
    by_contra hNot
    have hAt (w : ℝ) (hw : w ∈ Icc (-((2*n:ℕ):ℝ)) ((2*n:ℕ):ℝ)) : |f 0 w| ≤ 2*b :=
      le_of_not_gt (fun hh ↦ hNot ⟨w,hw,hh⟩)
    have hsum := abs_sub (f 0 (y-x')) (f 0 (-x'))
    have hpos : 0 < η*(n:ℝ) := mul_pos hη (Nat.cast_pos.mpr hn)
    have hh : |f 0 (y-x')| + |f 0 (-x')| ≤ 4*b := by linarith only [hAt _ hA,hAt _ hB]
    have hb' : 4*b = η*(n:ℝ)/2 := by dsimp [b]; ring
    linarith only [hh,hsum,hle,hpos,hb']
  refine (measure_mono hSub).trans ?_
  have hb : 0 < b := by dsimp [b]; positivity
  simpa only [show 2*(2*n)+1 = 4*n+1 by omega] using hTail (2*n) b hb



private theorem tendsto_linear_mul_exp_decay (C α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (4*(n:ℝ)+1)*exp (C-α*n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ exp (-α*(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_zero,one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 α hα).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ (n:ℝ)*exp (-α*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα).comp tendsto_natCast_atTop_atTop
  have h := ((h1.const_mul (4:ℝ)).add h0).const_mul (exp C)
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro n
  rw [show C-α*(n:ℝ) = C+(-α*(n:ℝ)) by ring, exp_add]
  ring

private theorem tendsto_linear_mul_polynomial_decay (C α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (4*(n:ℝ)+1)*(C/(α*n)^8)) atTop (𝓝 0) := by
  have h7 : Tendsto (fun n : ℕ ↦ ((n:ℝ)^7)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (7:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h8 : Tendsto (fun n : ℕ ↦ ((n:ℝ)^8)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h := ((h7.const_mul (4:ℝ)).add h8).const_mul (C/α^8)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn₀ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (Nat.lt_of_succ_le hn))
  field_simp

/-- In the iterated growing-window then growing-dimension regime, the
full-depth restored rectangle process stays within any prescribed
linear tolerance of its deterministic slope throughout the window. -/
theorem eventually_measure_restoredBrownianRectangle_deviation_le
    {x' : ℝ} (hx' : 0 ≤ x') {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, (standardAiryEdgeBrownianMelonLaw k).toMeasure
      {f | ∃ y ∈ Icc (-(n:ℝ)) n, η*n ≤
        |restoredRectangleEndpointCenter (standardBrownianRectangleEndpointPath x' k f) y-2*x'*y|} ≤ ε := by
  obtain ⟨D,_,hBound⟩ := exists_limsup_measure_restoredBrownianRectangle_deviation_le hx'
  let α := η/8
  let β := airyKernel 0 0/2 * α
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := mul_pos (half_pos airyKernel_zero_pos) hα
  have hU := tendsto_linear_mul_exp_decay airyDiagonalExponentialIntegral α hα
  have hL := tendsto_linear_mul_exp_decay 0 β hβ
  have hP := tendsto_linear_mul_polynomial_decay D α hα
  let T (n : ℕ) := (((4*n+1:ℕ):ℝ) *
    (exp (airyDiagonalExponentialIntegral-η*n/8) +
      exp (-(airyKernel 0 0/2)*(η*n/8)) + D/(η*n/8)^8))
  have hT : Tendsto T atTop (𝓝 0) := by
    have h := (hU.add hL).add hP
    simp only [add_zero] at h
    apply h.congr
    intro n
    unfold T
    rw [show α*(n:ℝ) = η*n/8 by dsimp [α]; ring,
      show 0-β*(n:ℝ) = -(airyKernel 0 0/2)*(η*n/8) by dsimp [α,β]; ring]
    push_cast
    ring
  have hExp : ∀ᶠ n in atTop, ENNReal.ofReal (T n) < ε := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
    rw [ENNReal.ofReal_zero] at h
    exact h.eventually_lt_const hε
  have hx : ∀ᶠ n : ℕ in atTop, x' ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x'
  filter_upwards [hExp,hx,eventually_ge_atTop 1] with n hn hxN hN
  have h := (hBound n (Nat.lt_of_succ_le hN) hxN η hη).trans_lt hn
  exact (eventually_lt_of_limsup_lt h).mono fun _ hk ↦ hk.le

end HalfSpaceKPZ.Polymer
