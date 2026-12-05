module

public import HalfSpaceKPZ.Polymer.LineEnsembleGeodesicBracket
public import HalfSpaceKPZ.Polymer.BrownianMelonRectangleOscillation
public import HalfSpaceKPZ.Polymer.AiryHighRankWindowConcentration
public import HalfSpaceKPZ.Polymer.AiryEntranceJumpCost
public import HalfSpaceKPZ.Polymer.LineEnsembleInfiniteGeodesic
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Lower tightness at a fixed rank of Brownian rectangle geodesics -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology BigOperators

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

private theorem sum_square_clock_increments {n : ℕ} (u : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (u i.succ^2-u i.castSucc^2)) = u (Fin.last n)^2-u 0^2 := by
  induction n with
  | zero => simp [Fin.last_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change u 1^2-u 0^2+(∑ i : Fin n, (u i.succ.succ^2-u i.castSucc.succ^2)) = _
    have ht := ih (u ∘ Fin.succ)
    simp only [Function.comp_def,Fin.succ_last,Fin.succ_zero_eq_one] at ht
    rw [ht]
    ring

/-- A common quadratic function telescopes along every path. Bounds on
the restored ranks therefore bound the restored last-passage value. -/
theorem lineEnsembleLastPassage_restore_square_le (f : ℕ → C(ℝ,ℝ)) (j : ℕ) {s t A B : ℝ} (hst : s ≤ t)
    (h : ∀ i ≤ j, ∀ u ∈ Icc s t, -A ≤ f i u+u^2 ∧ f i u+u^2 ≤ B) :
    lineEnsembleLastPassage f 0 j s t+t^2-s^2 ≤ ((j:ℝ)+1)*(A+B) := by
  obtain ⟨u,hu,hMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f 0 j hst
  rw [hMax]
  have hClock (i : Fin (j+2)) : u i ∈ Icc s t :=
    ⟨hu.2.1 ▸ hu.1 (Fin.zero_le _),hu.2.2 ▸ hu.1 (Fin.le_last _)⟩
  have H (i : Fin (j+1)) : f (0+(j-i.val)) (u i.succ)-f (0+(j-i.val)) (u i.castSucc) +
      ((u i.succ)^2-(u i.castSucc)^2) ≤ A+B := by
    have hLo := (h (0+(j-i.val)) (by omega) _ (hClock i.castSucc)).1
    have hHi := (h (0+(j-i.val)) (by omega) _ (hClock i.succ)).2
    linarith only [hLo,hHi]
  have hS := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ H i)
  simpa only [Finset.sum_add_distrib, sum_square_clock_increments, hu.2.1, hu.2.2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    lineEnsemblePathWeight, add_sub_assoc, mul_add] using hS

private theorem tendsto_airyprefix_linear_exp (C a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (2*(n:ℝ)+1)*exp (C-a*n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ exp (-a*(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_zero,one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ (n:ℝ)*exp (-a*(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).comp tendsto_natCast_atTop_atTop
  have h := ((h1.const_mul (2:ℝ)).add h0).const_mul (exp C)
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro n
  rw [show C-a*(n:ℝ) = C+(-a*(n:ℝ)) by ring, exp_add]
  ring

private theorem tendsto_airyprefix_linear_invPow (C a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (2*(n:ℝ)+1)*(C/(a*n)^8)) atTop (𝓝 0) := by
  have h7 : Tendsto (fun n : ℕ ↦ ((n:ℝ)^7)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (7:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h8 : Tendsto (fun n : ℕ ↦ ((n:ℝ)^8)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h := ((h7.const_mul (2:ℝ)).add h8).const_mul (C/a^8)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn₀ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (Nat.lt_of_succ_le hn))
  field_simp

private theorem tendsto_measure_parabolicAiry_restoredTop_abs_growingWindow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ parabolicAiryRankedPathLaw {f | ∃ u ∈ Icc (-(n:ℝ)) n,
      a*n < |f 0 u+u^2|}) atTop (𝓝 0) := by
  obtain ⟨D,_,hBound⟩ := exists_airyTop_growingWindow_tail_bound
  let b := a/2
  have hb : 0 < b := half_pos ha
  let E (n : ℕ) : Set Paths := {f | ∃ u ∈ Icc (-(n:ℝ)) n, a*n < |f 0 u+u^2|}
  let T (n : ℕ) := (2*(n:ℝ)+1)*
    (exp (airyDiagonalExponentialIntegral-b*n)+exp (-(airyKernel 0 0/2)*(b*n))+D/(b*n)^8)
  have hBound' : ∀ᶠ n : ℕ in atTop, parabolicAiryRankedPathLaw (E n) ≤ ENNReal.ofReal (T n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hE : E n = ⋃ u : Icc (-(n:ℝ)) n, {f : Paths | a*n < |f 0 u.val+u.val^2|} := by
      ext f
      simp only [E,mem_ofPred_eq,mem_iUnion,Subtype.exists,exists_prop]
    have mE : MeasurableSet (E n) := by
      rw [hE]
      exact (isOpen_iUnion fun u : Icc (-(n:ℝ)) n ↦ isOpen_lt continuous_const
        (((continuous_eval_const u.val).comp (continuous_apply (0:ℕ))).add continuous_const).abs).measurableSet
    rw [parabolicAiryRankedPathLaw_eq_map, Measure.map_apply measurable_parabolicAiryRankedPathShift mE]
    have hPre : parabolicAiryRankedPathShift ⁻¹' E n = {f : Paths | ∃ u ∈ Icc (-(n:ℝ)) n,
        2*(b*n) < |f 0 u|} := by
      ext f
      simp only [E,mem_preimage,mem_ofPred_eq,parabolicAiryRankedPathShift_apply,sub_add_cancel,
        show 2*(b*(n:ℝ)) = a*n by unfold b; ring]
    rw [hPre]
    simpa only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      hBound n (b*n) (mul_pos hb (Nat.cast_pos.mpr (Nat.lt_of_succ_le hn)))
  let c := airyKernel 0 0/2*b
  have hc : 0 < c := mul_pos (half_pos airyKernel_zero_pos) hb
  have hT : Tendsto T atTop (𝓝 0) := by
    have h := ((tendsto_airyprefix_linear_exp airyDiagonalExponentialIntegral b hb).add
      (tendsto_airyprefix_linear_exp 0 c hc)).add (tendsto_airyprefix_linear_invPow D b hb)
    simp only [add_zero] at h
    apply h.congr
    intro n
    unfold T
    rw [show 0-c*(n:ℝ) = -(airyKernel 0 0/2)*(b*n) by unfold c; ring]
    ring
  have hTT : Tendsto (ENNReal.ofReal ∘ T) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTT
    (Eventually.of_forall fun _ ↦ zero_le) hBound'

private theorem eventually_classicalPrefix_lower {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ᶠ n : ℕ in atTop, ∀ i ≤ j,
      ∀ u ∈ Icc (-(n:ℝ)) n, -a*n ≤ f i u+u^2 := by
  let c := 2*airyClassicalRankConstant
  have hp := airyClassicalRankConstant_pos
  have hCl := ae_parabolicAiryRankedPathLaw_window_classical_band (lo := airyClassicalRankConstant/2)
    (hi := c) (half_pos hp) (by linarith only [hp]) (by unfold c; linarith only [hp])
  have hC : Tendsto (fun n : ℕ ↦ c*((n:ℝ)+1)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply,mul_zero] using h.const_mul c
  have hCompare : ∀ᶠ n : ℕ in atTop, c*((n:ℝ)+1)^(2/3:ℝ) ≤ a*n := by
    filter_upwards [hC.eventually_lt_const (half_pos ha),eventually_ge_atTop 1] with n hn hn₁
    have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
    have hx : 0 < (n:ℝ)+1 := by linarith only [hN]
    have hh : c*((n:ℝ)+1)^(2/3:ℝ) = (c*((n:ℝ)+1)^(-(1/3):ℝ))*((n:ℝ)+1) := by
      have he : ((n:ℝ)+1)^(2/3:ℝ) = ((n:ℝ)+1)^(-(1/3:ℝ))*((n:ℝ)+1) := by
        calc
          _ = ((n:ℝ)+1)^(-(1/3:ℝ)+1) := by norm_num
          _ = _ := by rw [rpow_add hx,rpow_one]
      rw [he]
      ring
    rw [hh]
    exact (mul_le_mul_of_nonneg_right hn.le hx.le).trans (by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hN)])
  filter_upwards [hCl,ae_parabolicAiryRankedPathLaw_rank_order] with f hf ho
  filter_upwards [hf,hCompare,eventually_ge_atTop j] with n hn hcomp hj
  intro i hi u hu
  have hR := (hn u (abs_le.mpr hu)).1
  have hO := ho u (hi.trans hj)
  push_cast at hR
  linarith only [hR,hO,hcomp]

private theorem tendsto_measure_classicalPrefix_lower_failure {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ parabolicAiryRankedPathLaw {f | ∃ i ≤ j,
      ∃ u ∈ Icc (-(n:ℝ)) n, f i u+u^2 < -a*n}) atTop (𝓝 0) := by
  let E (n : ℕ) : Set Paths := {f | ∃ i ≤ j, ∃ u ∈ Icc (-(n:ℝ)) n, f i u+u^2 < -a*n}
  have mE (n : ℕ) : MeasurableSet (E n) := by
    have he : E n = ⋃ i : Fin (j+1), ⋃ u : Icc (-(n:ℝ)) n,
        {f : Paths | f i.val u.val+u.val^2 < -a*n} := by
      ext f
      simp only [E,mem_ofPred_eq,mem_iUnion,Fin.exists_iff,Subtype.exists,Nat.lt_succ_iff,exists_prop]
    rw [he]
    exact (isOpen_iUnion fun i : Fin (j+1) ↦ isOpen_iUnion fun u : Icc (-(n:ℝ)) n ↦
      isOpen_lt (((continuous_eval_const u.val).comp (continuous_apply i.val)).add continuous_const)
        continuous_const).measurableSet
  rw [← measure_empty (μ := parabolicAiryRankedPathLaw)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty mE
  filter_upwards [eventually_classicalPrefix_lower ha j] with f hf
  filter_upwards [hf] with n hn
  exact iff_of_false (fun ⟨i,hi,u,hu,h⟩ ↦ h.not_ge (hn i hi u hu)) (notMem_empty f)

/-- At every fixed depth the restored passage from terminal time `-n` into
any fixed endpoint has vanishing positive linear upper deviations. -/
theorem tendsto_measure_parabolicAiry_restoredFixedDepth_upper {a : ℝ} (ha : 0 < a)
    (j : ℕ) (y : ℝ) : Tendsto (fun n : ℕ ↦ parabolicAiryRankedPathLaw {f |
      a*n ≤ lineEnsembleLastPassage f 0 j (-(n:ℝ)) y+y^2-(n:ℝ)^2}) atTop (𝓝 0) := by
  let b := a/(4*((j:ℝ)+1))
  have hb : 0 < b := by unfold b; positivity
  have hy : ∀ᶠ n : ℕ in atTop, |y| ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hUpper := tendsto_measure_parabolicAiry_restoredTop_abs_growingWindow hb
  have hLower := tendsto_measure_classicalPrefix_lower_failure hb j
  have hM := hUpper.add hLower
  rw [zero_add] at hM
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [hy,eventually_ge_atTop 1] with n hn hn₁
  let U : Set Paths := {f | ∃ u ∈ Icc (-(n:ℝ)) n, b*n < |f 0 u+u^2|}
  let V : Set Paths := {f | ∃ i ≤ j, ∃ u ∈ Icc (-(n:ℝ)) n, f i u+u^2 < -b*n}
  let W : Set Paths := {f | ∀ t : ℝ, Antitone (fun i ↦ f i t)}
  have hW : ∀ᵐ f ∂parabolicAiryRankedPathLaw, f ∈ W := ae_parabolicAiryRankedPathLaw_rank_order
  refine (measure_mono_ae (t := U ∪ V) ?_).trans (measure_union_le U V)
  filter_upwards [hW] with f hf hF
  by_contra h
  have hU' : f ∉ U := fun h' ↦ h (Or.inl h')
  have hV' : f ∉ V := fun h' ↦ h (Or.inr h')
  have hL (i : ℕ) (hi : i ≤ j) (u : ℝ) (hu : u ∈ Icc (-(n:ℝ)) y) :
      -(b*n) ≤ f i u+u^2 ∧ f i u+u^2 ≤ b*n := by
    have hu' : u ∈ Icc (-(n:ℝ)) n := ⟨hu.1,hu.2.trans (le_abs_self y |>.trans hn)⟩
    have h₁ : -b*n ≤ f i u+u^2 := le_of_not_gt fun hh ↦ hV' ⟨i,hi,u,hu',hh⟩
    have h₂ : f 0 u+u^2 ≤ b*n := (le_abs_self _).trans (le_of_not_gt fun hh ↦ hU' ⟨u,hu',hh⟩)
    exact ⟨by linarith only [h₁],by linarith only [hf u (Nat.zero_le i),h₂]⟩
  have hst := (abs_le.mp hn).1
  have hSh := lineEnsembleLastPassage_restore_square_le f j (A := b*n) (B := b*n) hst hL
  have hConst : ((j:ℝ)+1)*(b*n+b*n) = a*n/2 := by
    unfold b
    field_simp
    ring
  have hPos := mul_pos ha (Nat.cast_pos.mpr (Nat.lt_of_succ_le hn₁))
  have hF' : a*n ≤ lineEnsembleLastPassage f 0 j (-(n:ℝ)) y+y^2-(n:ℝ)^2 := hF
  rw [hConst,neg_sq] at hSh
  linarith only [hSh,hF',hPos]

/-- For each fixed rank, every optimizer of the actual full-depth Brownian
rectangle enters that rank in a tight lower window as the dimension grows.
The window may depend on the rank and the target endpoint. -/
theorem eventually_measure_brownianRectangle_fixedRank_entrance_below_le
    {x : ℝ} (hx : 0 < x) (j : ℕ) (y : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (standardAiryEdgeBrownianMelonLaw n).toMeasure {f |
        ∃ p ∈ lineEnsembleJumpTimes n (standardAiryEdgeBrownianSource x n) y,
          lineEnsembleLastPassage f 0 n (standardAiryEdgeBrownianSource x n) y =
            lineEnsemblePathWeight f 0 n p ∧ lineEnsembleReverseJumpTimes n p (j+1) < -(N:ℝ)} ≤ ε := by
  let μ := parabolicAiryRankedPathLaw
  let μs := standardAiryEdgeBrownianMelonLaw
  let d := x/4
  let s := standardAiryEdgeBrownianSource x
  let A (N : ℕ) (f : Paths) := lineEnsembleLastPassage f 0 j (-(N:ℝ)) y+y^2-(N:ℝ)^2
  let H (n : ℕ) (f : Paths) := restoredRectangleEndpointCenter (standardBrownianRectangleEndpointPath x n f)
  let U (N : ℕ) : Set Paths := {f | (x/2)*N ≤ A N f}
  let V (N n : ℕ) : Set Paths := {f | ∃ u ∈ Icc (-(N:ℝ)) N, d*N ≤ |H n f u-2*x*u|}
  have hd : 0 < d := by unfold d; positivity
  have hε₂ : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨q,hq,hqε⟩ := exists_between hε₂
  have cA (N : ℕ) : Continuous (A N) := by
    unfold A
    have c : Continuous (fun f : Paths ↦ lineEnsembleLastPassage f 0 j (-(N:ℝ)) y) :=
      (continuous_lineEnsembleLastPassage 0 j).comp
        (f := fun f : Paths ↦ (f,(-(N:ℝ),y))) (continuous_id.prodMk continuous_const)
    exact (c.add continuous_const).sub continuous_const
  have hU (N : ℕ) : IsClosed (U N) := isClosed_le continuous_const (cA N)
  have hMass : ∀ᶠ N : ℕ in atTop, μ (U N) < q :=
    (tendsto_measure_parabolicAiry_restoredFixedDepth_upper (half_pos hx) j y).eventually_lt_const hq
  have hV : ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (μs n).toMeasure (V N n) ≤ ε/2 :=
    eventually_measure_restoredBrownianRectangle_deviation_le hx.le hd hε₂
  have hyN : ∀ᶠ N : ℕ in atTop, 4*|y| ≤ (N:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hMass,hV,hyN,eventually_ge_atTop 1] with N hUN hVN hyN hN
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.lt_of_succ_le hN)
  have hyAbs : |y| ≤ (N:ℝ) := by linarith only [hyN,abs_nonneg y]
  have hwy : -(N:ℝ) ≤ y := (abs_le.mp hyAbs).1
  have hLim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_standardAiryEdgeBrownianMelonLaw (hU N)
  have hUN' : ∀ᶠ n : ℕ in atTop, (μs n).toMeasure (U N) ≤ ε/2 :=
    (eventually_lt_of_limsup_lt (hLim.trans_lt (hUN.trans hqε))).mono fun _ h ↦ h.le
  filter_upwards [hUN',hVN,(tendsto_standardAiryEdgeBrownianSource x).eventually_le_atBot (-(N:ℝ)),
    eventually_ge_atTop j] with n hUₙ hVₙ hs hn
  refine (measure_mono (t := U N ∪ V N n) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hUₙ hVₙ).trans_eq (ENNReal.add_halves ε)))
  rintro f ⟨p,hp,hMax,hEarly⟩
  by_contra hBad
  have hU' : A N f < (x/2)*N := lt_of_not_ge fun h ↦ hBad (Or.inl h)
  have hV' (u : ℝ) (hu : u ∈ Icc (-(N:ℝ)) N) : |H n f u-2*x*u| < d*N :=
    lt_of_not_ge fun h ↦ hBad (Or.inr ⟨u,hu,h⟩)
  have hLeft := (abs_lt.mp (hV' (-(N:ℝ)) ⟨le_rfl,by linarith only [hN₀]⟩)).2
  have hRight := (abs_lt.mp (hV' y (abs_le.mp hyAbs))).1
  have hSlope : 2*x*|y| ≤ (x/2)*N := by nlinarith only [mul_le_mul_of_nonneg_left hyN hx.le]
  have hB : (x/2)*N < H n f y-H n f (-(N:ℝ)) := by
    unfold d at hLeft hRight
    have h := mul_le_mul_of_nonneg_left (neg_abs_le y) (show 0 ≤ 2*x by positivity)
    nlinarith only [hN₀,hx,hLeft,hRight,hSlope,h,mul_pos hx hN₀]
  have hRow : H n f y-H n f (-(N:ℝ)) =
      lineEnsembleLastPassage f 0 n (s n) y-lineEnsembleLastPassage f 0 n (s n) (-(N:ℝ)) +y^2-(N:ℝ)^2 := by
    rw [show H n f y-H n f (-(N:ℝ)) =
      standardBrownianRectangleEndpointPath x n f y-standardBrownianRectangleEndpointPath x n f (-(N:ℝ)) +
        y^2-(-(N:ℝ))^2 by simp only [H,restoredRectangleEndpointCenter_apply]; ring]
    rw [standardBrownianRectangleEndpointPath_apply_of_source_le _ _ _ (hs.trans hwy),
      standardBrownianRectangleEndpointPath_apply_of_source_le _ _ _ hs,neg_sq]
    ring
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hClock : lineEnsembleReverseJumpTimes (j+l) p (j+1) = p ⟨l,by omega⟩ := by
    unfold lineEnsembleReverseJumpTimes
    congr 1
    apply Fin.ext
    change j+l+1-(j+1) = l
    omega
  rw [hClock] at hEarly
  obtain ⟨q,hq,hqMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f 0 j (le_refl (-(N:ℝ)))
  have hCut := lineEnsembleLastPassage_increment_le_of_ordered_entrance f 0 j l
    hp hq hMax hqMax hEarly.le hwy
  have hSame : lineEnsembleLastPassage f 0 j (-(N:ℝ)) (-(N:ℝ)) = 0 := lineEnsembleLastPassage_self ..
  rw [hRow] at hB
  unfold A at hU'
  linarith only [hCut,hSame,hB,hU']

end HalfSpaceKPZ.Polymer
