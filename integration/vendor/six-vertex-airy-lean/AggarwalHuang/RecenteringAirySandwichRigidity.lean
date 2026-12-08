import AHPortCompat
import AggarwalHuang.RecenteringNestedBridge
import AggarwalHuang.AiryPathRigidity

/-!
# Airy rigidity on the perturbed windows in Section 20.3
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Airy SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem curvedAiryReferenceHeight_rescale {q : ℝ} (hq : q ≠ 0) (i : ℕ) (t : ℝ) :
    curvedAiryReferenceHeight q i t = q⁻¹ * airyReferenceHeight i (q^2*t) := by
  unfold curvedAiryReferenceHeight airyRankConstant airyReferenceHeight
  field_simp [hq]

private theorem prop20MovedAiry_error (lower : Bool) (n i : ℕ) (t : ℝ) (L : Ensemble)
    (hq : 0 < prop20CurveScale lower n) :
    prop20MovedAiry lower n L i t -
      (curvedAiryReferenceHeight (prop20CurveScale lower n) i t + prop20VerticalShift lower n) =
      (prop20CurveScale lower n)⁻¹ *
        (L i ((prop20CurveScale lower n)^2*t) -
          airyReferenceHeight i ((prop20CurveScale lower n)^2*t)) := by
  simp only [prop20MovedAiry, affineShift_apply, parabolicRescale_apply, zero_mul, zero_add,
    curvedAiryReferenceHeight_rescale hq.ne']
  ring

private theorem eventually_prop20_moved_scales :
    ∀ᶠ n in atTop, ∀ lower : Bool, prop20CurveScale lower n ∈ Icc (1 / 2 : ℝ) 2 := by
  have h (lower : Bool) := (tendsto_prop20CurveScale lower).eventually
    (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [h true, h false] with n hT hF lower
  cases lower
  · exact ⟨hF.1.le, hF.2.le⟩
  · exact ⟨hT.1.le, hT.2.le⟩

private theorem prop20Radius_le_size (n : ℕ) : prop20Radius n ≤ prop20Size n := by
  change prop20Size n ^ (1 / 3 : ℝ) ≤ prop20Size n
  rw [← Real.rpow_one (prop20Size n)] at ⊢
  rw [Real.rpow_one]
  have hx : 1 ≤ prop20Size n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 / 3 : ℝ) ≤ 1)

private theorem prop20SmallRank_le_size (n : ℕ) :
    (prop20SmallRank n : ℝ) ≤ 2 * prop20Size n := by
  have hx : 1 ≤ prop20Size n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have h := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 / 6 : ℝ) ≤ 1)
  exact (prop20SmallRank_bounds n).2.trans
    (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using h) (by norm_num))

def prop20AirySandwichError (C : ℝ) (n : ℕ) : ℝ := 8 * C / prop20Size n

theorem tendsto_prop20AirySandwichError (C : ℝ) :
    Tendsto (prop20AirySandwichError C) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp tendsto_prop20Size
  unfold prop20AirySandwichError
  simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
    h.const_mul (8 * C)

/-- A polynomial list of ranks obeys the logarithmic path tolerance
uniformly under any of the near-identity Airy perturbations. -/
theorem eventually_rescaledAiry_profile_bounds
    {S : Measure Ensemble} {B C c : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hc : 0 < c)
    (hWin : ∀ (i : ℕ) (T u : ℝ), 1 ≤ T → B * Real.log ((i : ℝ) + 2) ≤ u →
      S {L | ∃ t ∈ Icc (-T) T,
        u * ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ)) < |L i t - airyReferenceHeight i t|} ≤
        ENNReal.ofReal (C * T * Real.exp (-c*u))) :
    ∀ᶠ n in atTop, ∀ (R : ℕ), (R : ℝ) ≤ 3 * prop20Size n ^ (15 : ℕ) →
      ∀ q ∈ Icc (1 / 2 : ℝ) 2, ∀ u : ℝ,
      S {L | ∃ i : Fin R, ∃ t ∈ Icc (-prop20Radius n) (prop20Radius n),
        prop20SandwichEndpointError n i <
          |affineShift 0 u (parabolicRescale q L) i t -
            (curvedAiryReferenceHeight q i t + u)|} ≤
        ENNReal.ofReal (12 * C / prop20Size n) := by
  let threshold := max (40 * B + 1) (34 / c + 1)
  have hLogLim := Real.tendsto_log_atTop.comp tendsto_prop20Size
  filter_upwards [tendsto_prop20Size.eventually_ge_atTop 4,
    hLogLim.eventually_ge_atTop threshold] with n hX hLog R hR q hQ u
  let x := prop20Size n
  let T := prop20Radius n
  let l := Real.log x
  let v := l ^ (3 : ℕ) / 2
  have hx : 0 < x := by unfold x; linarith
  have hlB : 40 * B + 1 ≤ l := (le_max_left _ _).trans hLog
  have hlC : 34 / c + 1 ≤ l := (le_max_right _ _).trans hLog
  have hl : 1 ≤ l := by linarith
  have hll : l ≤ l^2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ l) (sub_nonneg.mpr hl)]
  have hq : 0 < q := (show (0 : ℝ) < 1/2 by norm_num).trans_le hQ.1
  have hqi : q⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ hq).mpr (by linarith only [hQ.1])
  have hq2 : q^2 ≤ 4 := by
    have hh := mul_nonneg (sub_nonneg.mpr hQ.2) (show 0 ≤ 2+q by positivity)
    nlinarith only [hh]
  let Bad (i : Fin R) : Set Ensemble :=
    {L | ∃ t ∈ Icc (-(4*T)) (4*T), v*((i.val:ℝ)+1)^(-(1/3:ℝ)) <
      |L i t - airyReferenceHeight i t|}
  have hSub : {L : Ensemble | ∃ i : Fin R, ∃ t ∈ Icc (-T) T, prop20SandwichEndpointError n i <
      |affineShift 0 u (parabolicRescale q L) i t - (curvedAiryReferenceHeight q i t + u)|} ⊆
      ⋃ i, Bad i := by
    rintro L ⟨i,t,ht,hTest⟩
    refine mem_iUnion.mpr ⟨i, q^2*t, ?_, ?_⟩
    · apply abs_le.mp
      rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
      exact mul_le_mul hq2 (abs_le.mpr ht) (abs_nonneg _) (by norm_num)
    · by_contra! h
      simp only [affineShift_apply, zero_mul, zero_add, parabolicRescale_apply,
        curvedAiryReferenceHeight_rescale hq.ne'] at hTest
      have hr : q⁻¹ * L i (q^2*t) + u - (q⁻¹*airyReferenceHeight i (q^2*t) + u) =
          q⁻¹*(L i (q^2*t)-airyReferenceHeight i (q^2*t)) := by ring
      rw [hr, abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le)] at hTest
      have hLe := mul_le_mul hqi h (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      have he : 2*(v*((i.val:ℝ)+1)^(-(1/3:ℝ))) = prop20SandwichEndpointError n i := by
        change 2*(l^3/2*((i.val:ℝ)+1)^(-(1/3:ℝ))) = l^3*((i.val:ℝ)+1)^(-(1/3:ℝ))
        ring
      rw [he] at hLe
      exact (not_lt_of_ge hLe) hTest
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hEach (i : Fin R) : S (Bad i) ≤ ENNReal.ofReal (C*(4*T)*Real.exp (-c*v)) := by
    apply hWin
    · linarith only [one_le_prop20Radius n]
    · have hi : (i.val : ℝ) + 1 ≤ R := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      have hPow : 1 ≤ x ^ (15 : ℕ) := one_le_pow₀ (by linarith)
      have hi' : (i.val : ℝ) + 2 ≤ 4*x^15 := by linarith only [hi, hPow, hR]
      have hLogR := Real.log_le_log (show 0 < (i.val : ℝ) + 2 by positivity) hi'
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity), Real.log_pow] at hLogR
      norm_num at hLogR
      change Real.log ((i.val : ℝ)+2) ≤ Real.log 4 + 15*l at hLogR
      have h4 : Real.log 4 ≤ l := Real.log_le_log (by norm_num) hX
      have hh : Real.log ((i.val:ℝ)+2) ≤ 16*l := by linarith only [hLogR,h4]
      have ht := mul_le_mul_of_nonneg_left hh hB.le
      have hB' : 32*B ≤ l^2 := by linarith
      have hBB := mul_le_mul_of_nonneg_right hB' (show 0 ≤ l by linarith)
      exact ht.trans (by unfold v; nlinarith only [hBB])
  refine (Finset.sum_le_sum fun i _ => hEach i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
  apply ENNReal.ofReal_le_ofReal
  have hcl : 34 ≤ c*l := by
    have hh := (div_le_iff₀ hc).mp (show 34/c ≤ l by linarith only [hlC])
    linarith only [hh]
  have hcl' : 34 ≤ c*l^2 := hcl.trans (mul_le_mul_of_nonneg_left hll hc.le)
  have hexp : Real.exp (-c*v) ≤ (x^17)⁻¹ := by
    rw [← Real.exp_log hx, ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hcl' (show 0 ≤ l by linarith)
    change -c*(l^3/2) ≤ -(17*l)
    nlinarith only [hh]
  have hT : T ≤ x := prop20Radius_le_size n
  calc
    _ ≤ (3*x^15)*(C*(4*x)*(x^17)⁻¹) := by
      gcongr
      exact mul_nonneg (mul_nonneg hC (mul_nonneg (by norm_num) (pos_prop20Radius n).le)) (Real.exp_nonneg _)
    _ = _ := by change _ = 12*C/x; field_simp [hx.ne']; ring

set_option maxHeartbeats 900000 in
/-- The Airy window rigidity estimate controls all four Airy events in
(20.24), including after the diffusion-preserving time dilation. -/
theorem hasProp20AirySandwichControl_of_window_rigidity
    {S : Measure Ensemble} [IsProbabilityMeasure S] {B C c : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hc : 0 < c)
    (hWin : ∀ (i : ℕ) (T u : ℝ), 1 ≤ T → B * Real.log ((i : ℝ) + 2) ≤ u →
      S {L | ∃ t ∈ Icc (-T) T,
        u * ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ)) < |L i t - airyReferenceHeight i t|} ≤
        ENNReal.ofReal (C * T * Real.exp (-c*u))) :
    HasProp20AirySandwichControl S (prop20AirySandwichError C) (prop20AirySandwichError C) := by
  let r := max (6 * B + 1) (6 / c + 1)
  have hLogLim := Real.tendsto_log_atTop.comp tendsto_prop20Size
  suffices ∀ᶠ n in atTop, ∀ lower : Bool, (S.map (prop20MovedAiry lower n)).real
      (prop20AirySandwichGood lower n)ᶜ ≤ prop20AirySandwichError C n by
    exact this.mono fun _ hn => ⟨hn true, hn false⟩
  filter_upwards [eventually_prop20_moved_scales, eventually_prop20_smallRank_ge 2,
    tendsto_prop20Size.eventually_ge_atTop 3, hLogLim.eventually_ge_atTop r]
    with n hnScale hnRank hnThree hnLog lower
  let x := prop20Size n
  let T := prop20Radius n
  let m := prop20SmallBottom n
  let q := prop20CurveScale lower n
  let l := Real.log x
  let u := l ^ (3 : ℕ) / 2
  have hx : 3 ≤ x := hnThree
  have hx0 : 0 < x := by linarith
  have hLogB : 6 * B + 1 ≤ l := (le_max_left _ _).trans hnLog
  have hLogC : 6 / c + 1 ≤ l := (le_max_right _ _).trans hnLog
  have hl : 1 ≤ l := by linarith
  have hqu : q ≤ 2 := (hnScale lower).2
  have hql : 1 / 2 ≤ q := (hnScale lower).1
  have hq : 0 < q := by linarith
  have hT : 0 < T := pos_prop20Radius n
  have ht : 1 ≤ 4 * T := by linarith only [one_le_prop20Radius n]
  have hb (i : Fin (m + 2)) : B * Real.log ((i.val : ℝ) + 2) ≤ u := by
    have hi_nat : i.val + 1 ≤ prop20SmallRank n := by
      have hi := i.isLt
      unfold m prop20SmallBottom at hi
      omega
    have hi : (i.val : ℝ) + 1 ≤ (prop20SmallRank n : ℝ) := by exact_mod_cast hi_nat
    have hix : (i.val : ℝ) + 2 ≤ 3 * x := by
      linarith only [hi, prop20SmallRank_le_size n, hx]
    have hlog := Real.log_le_log (show 0 < (i.val : ℝ) + 2 by positivity) hix
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hx0.ne'] at hlog
    have hLog3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    have h1 : B * Real.log ((i.val : ℝ) + 2) ≤ 2 * B * l := by
      have hp := mul_le_mul_of_nonneg_left (show Real.log ((i.val : ℝ) + 2) ≤ 2*l by
        change Real.log 3 ≤ l at hLog3
        change Real.log ((i.val : ℝ) + 2) ≤ Real.log 3 + l at hlog
        linarith only [hlog, hLog3]) hB.le
      linarith only [hp]
    have hl2 : l ≤ l^2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ l) (sub_nonneg.mpr hl)]
    have hlB : 4 * B ≤ l^2 := by linarith only [hLogB, hl2, hB]
    have h := mul_le_mul_of_nonneg_right hlB (show 0 ≤ l by linarith)
    exact h1.trans (by dsimp only [u]; nlinarith only [h])
  let Bad (i : Fin (m + 2)) : Set Ensemble :=
    {L | ∃ t ∈ Icc (-(4 * T)) (4 * T),
      u * ((i.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) < |L i t - airyReferenceHeight i t|}
  have hSub : prop20MovedAiry lower n ⁻¹' (prop20AirySandwichGood lower n)ᶜ ⊆ ⋃ i, Bad i := by
    intro L hL
    by_contra hBad
    have hEvery (i : Fin (m + 2)) (t : ℝ) (ht : t ∈ Icc (-T) T) :
        |prop20MovedAiry lower n L i t -
          (curvedAiryReferenceHeight q i t + prop20VerticalShift lower n)| ≤
          prop20SandwichEndpointError n i := by
      have hNot : L ∉ Bad i := fun h => hBad (mem_iUnion.mpr ⟨i, h⟩)
      have htime : q^2*t ∈ Icc (-(4 * T)) (4 * T) := by
        have hq2 : q^2 ≤ 4 := by
          have hProd := mul_nonneg (sub_nonneg.mpr hqu) (show 0 ≤ 2 + q by positivity)
          nlinarith only [hProd]
        have hAbs : |q^2*t| ≤ 4*T := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
          exact mul_le_mul hq2 (abs_le.mpr ht) (abs_nonneg t) (by norm_num)
        exact abs_le.mp hAbs
      have hh : |L i (q^2*t) - airyReferenceHeight i (q^2*t)| ≤
          u * ((i.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) :=
        le_of_not_gt fun h => hNot ⟨q^2*t, htime, h⟩
      rw [prop20MovedAiry_error lower n i t L hq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le)]
      have hi : q⁻¹ ≤ 2 := by
        rw [← one_div]
        exact (div_le_iff₀ hq).mpr (by linarith only [hql])
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hd : 0 ≤ ((i.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by positivity
      calc
        _ ≤ 2 * (u * ((i.val : ℝ) + 1) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul hi hh (abs_nonneg _) (by norm_num)
        _ = _ := by unfold prop20SandwichEndpointError; change _ = l ^ (3 : ℕ) * _; dsimp [u]; ring
    have hGood : prop20MovedAiry lower n L ∈ prop20AirySandwichGood lower n := by
      refine ⟨fun i hi t ht => ?_, fun t ht => ?_⟩
      · have ht' : t ∈ Icc (-T) T := by
          rcases mem_insert_iff.mp ht with rfl | ht
          · exact ⟨le_rfl, by linarith⟩
          · rw [mem_singleton_iff.mp ht]
            exact ⟨by linarith, le_rfl⟩
        exact hEvery ⟨i, by omega⟩ t ht'
      · exact hEvery ⟨m + 1, by omega⟩ t ht
    exact hL hGood
  have hMeas : MeasurableSet (prop20AirySandwichGood lower n) :=
    measurableSet_topProfileEvent _ _ _ _ _
  have hBound : (S.map (prop20MovedAiry lower n)) (prop20AirySandwichGood lower n)ᶜ ≤
      ENNReal.ofReal (prop20AirySandwichError C n) := by
    rw [Measure.map_apply (measurable_prop20MovedAiry lower n) hMeas.compl]
    refine (measure_mono hSub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have hEach (i : Fin (m + 2)) : S (Bad i) ≤ ENNReal.ofReal (C * (4*T) * Real.exp (-c*u)) :=
      hWin i (4*T) u ht (hb i)
    refine (Finset.sum_le_sum fun i _ => hEach i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (m + 2))]
    apply ENNReal.ofReal_le_ofReal
    have hm : (m + 2 : ℕ) ≤ prop20SmallRank n := by unfold m prop20SmallBottom; omega
    have hCard : ((m + 2 : ℕ) : ℝ) ≤ 2*x :=
      (show ((m + 2 : ℕ) : ℝ) ≤ (prop20SmallRank n : ℝ) by exact_mod_cast hm).trans (prop20SmallRank_le_size n)
    have hl2 : l ≤ l^2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ l) (sub_nonneg.mpr hl)]
    have hcl : 6 ≤ c * l := by
      have h := (div_le_iff₀ hc).mp (show 6/c ≤ l by linarith only [hLogC])
      linarith only [h]
    have hcl2 : 6 ≤ c * l^2 := hcl.trans (mul_le_mul_of_nonneg_left hl2 hc.le)
    have hexp : Real.exp (-c*u) ≤ (x^3)⁻¹ := by
      rw [← Real.exp_log hx0, ← Real.exp_nat_mul, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      dsimp only [u]
      have h := mul_le_mul_of_nonneg_right hcl2 (show 0 ≤ l by linarith)
      change -c * (l ^ (3 : ℕ) / 2) ≤ -(3 * l)
      nlinarith only [h]
    have hT' : T ≤ x := prop20Radius_le_size n
    calc
      _ ≤ (2*x) * (C * (4*x) * (x^3)⁻¹) := by gcongr
      _ = prop20AirySandwichError C n := by
        unfold prop20AirySandwichError
        change (2*x) * (C * (4*x) * (x^3)⁻¹) = 8 * C / x
        field_simp [hx0.ne']
        ring
  have hNonneg : 0 ≤ prop20AirySandwichError C n :=
    div_nonneg (mul_nonneg (by norm_num) hC) hx0.le
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq (ENNReal.toReal_ofReal hNonneg)


/-- Once Lemma 20.2 is supplied, the verified Airy rigidity and the
ordered comparisons yield Proposition 20.1. -/
theorem hasProp20BridgeLimit_of_smallFloorRigidity
    {A : ProbabilityMeasure Ensemble} (hA : IsStationaryAiryLaw (A : Measure Ensemble))
    (hS : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {bad : ℕ → ℝ} (hBad : Tendsto bad atTop (𝓝 0))
    (hFloor : HasProp20SmallFloorRigidity bad) :
    HasProp20BridgeLimit ((A : Measure Ensemble).map scaledParabolicAiry) := by
  letI : IsProbabilityMeasure ((A : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  obtain ⟨B, C, c, hB, hC, hc, hWin⟩ := airyReferenceDeviation_path hA hS
  apply hasProp20BridgeLimit_of_floorRigidity hA hS hBad (tendsto_prop20AirySandwichError C)
    (tendsto_prop20AirySandwichError C) hFloor
  apply hasProp20AirySandwichControl_of_window_rigidity hB hC.le hc
  simpa only [airyReferenceResidual, airyRankScale] using hWin

end

end AggarwalHuang
