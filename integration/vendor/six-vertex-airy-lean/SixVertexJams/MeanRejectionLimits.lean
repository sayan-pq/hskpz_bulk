import SixVertexJams.MeanRejectionAsymptotic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Local uniformity of the continuous mean rejection estimate

The filled prefactor is analytic at the freezing parameter, and the
inverse spectral tilt is Lipschitz. These give the small-probe estimate.
-/

namespace SixVertexJams.Spectral

open Set Filter
open scoped Topology

noncomputable section

/-- A global Lipschitz bound for the inverse tilt on positive parameters. -/
theorem inverse_abs_diff_le (P : Parameters) :
    ∃ L : ℝ, 0 < L ∧ ∀ a b : ℝ, 0 < a → 0 < b →
      |P.inverse b - P.inverse a| ≤ L * |b - a| := by
  let w (x : ℝ) := |P.aAt x * P.bAt x / P.c|
  have ha : Continuous P.aAt :=
    (Inhomogeneous.continuous_spectralSine P.regime).comp (continuous_const.sub continuous_id)
  have hb : Continuous P.bAt :=
    (Inhomogeneous.continuous_spectralSine P.regime).comp (continuous_const.add continuous_id)
  have hw : Continuous w := ((ha.mul hb).div_const _).abs
  obtain ⟨x, hx, hMax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) P.gammaMinus)).exists_isMaxOn
    ⟨0, le_rfl, P.gammaMinus_pos.le⟩ hw.continuousOn
  let L := w x + 1
  have hL : 0 < L := by dsimp [L, w]; positivity
  have hDiff : ∀ a ∈ Ioi (0 : ℝ), DifferentiableAt ℝ P.inverse a :=
    fun a ha => (P.hasDerivAt_inverse ha).differentiableAt
  have hDeriv : ∀ a ∈ Ioi (0 : ℝ), ‖deriv P.inverse a‖ ≤ L := by
    intro a ha
    have hShift := P.inverse_mem_open ha
    have h := hMax (show P.inverse a ∈ Icc 0 P.gammaMinus from ⟨hShift.1.le, hShift.2.le⟩)
    rw [(P.hasDerivAt_inverse ha).deriv, Parameters.kernel, inv_div, Real.norm_eq_abs]
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨L, hL, fun a b ha hb => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le hDiff hDeriv ha hb

theorem exists_local_sub_one_le {f : ℝ → ℝ} (hF : f 0 = 1) (hA : AnalyticAt ℝ f 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ x : ℝ, |x| < ε →
      |f x - 1| ≤ C * |x| := by
  have hDiff := hA.differentiableAt.hasDerivAt
  let C := |deriv f 0| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hT := hDiff.tendsto_slope_zero
  have hEp : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x⁻¹ * (f x - 1)| < C := by
    have hh := hT.abs.eventually (gt_mem_nhds (show |deriv f 0| < C by dsimp [C]; linarith))
    simpa only [zero_add, smul_eq_mul, hF] using hh
  have hh := eventually_nhdsWithin_iff.mp hEp
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨ε, C, hε, hC, fun x hx => ?_⟩
  by_cases h0 : x = 0
  · simp [h0, hF]
  · have hBall : x ∈ Metric.ball 0 ε := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have ht := he hBall (show x ∈ ({0} : Set ℝ)ᶜ from h0)
    rw [abs_mul, abs_inv, ← div_eq_inv_mul] at ht
    exact ((div_lt_iff₀ (abs_pos.mpr h0)).mp ht).le

theorem exists_continuousRejectionPrefactor_local_bound (P : Parameters) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ x : ℝ, |x| < ε →
      |continuousRejectionPrefactor P x - 1| ≤ C * |x| :=
  exists_local_sub_one_le (by simp [continuousRejectionPrefactor])
    (analyticAt_continuousRejectionPrefactor_zero P)

theorem compact_spectral_arguments (P : Parameters) (J : Set (ℝ × ℝ))
    (hJ : IsCompact J) (hDom : ∀ q ∈ J, 0 < q.1 ∧ 0 < q.1 + q.2) :
    ∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioo 0 P.gammaMinus ∧
      ∀ q ∈ J, P.inverse (q.1 + q.2) ∈ S ∧ P.gammaMinus - P.inverse q.1 ∈ S := by
  let a (q : ℝ × ℝ) := P.inverse (q.1 + q.2)
  let b (q : ℝ × ℝ) := P.gammaMinus - P.inverse q.1
  have hA : ContinuousOn a J := by
    intro q hq
    exact (ContinuousAt.comp' (f := fun r : ℝ × ℝ => r.1 + r.2)
      (P.continuousAt_inverse (hDom q hq).2)
      (continuous_fst.add continuous_snd).continuousAt).continuousWithinAt
  have hB : ContinuousOn b J := by
    intro q hq
    have hb := (P.continuousAt_inverse (hDom q hq).1).comp continuous_fst.continuousAt
    exact (continuousAt_const.sub hb).continuousWithinAt
  refine ⟨a '' J ∪ b '' J, (hJ.image_of_continuousOn hA).union (hJ.image_of_continuousOn hB),
    ?_, fun q hq => ⟨Or.inl ⟨q, hq, rfl⟩, Or.inr ⟨q, hq, rfl⟩⟩⟩
  rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact P.inverse_mem_open (hDom q hq).2
  · exact P.complement_mem (P.inverse_mem_open (hDom q hq).1)

/-- The estimate (3.13) on compact subsets of the admissible parameter domain. -/
theorem continuous_meanRejection_estimate_on_compact (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ 0 < q.1 + q.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (q : ℝ × ℝ), q ∈ J →
      |Real.exp (-(n + 1 : ℝ) * continuousRejectionRate P q.1 q.2) *
        Probe.meanRejectionTransform P.weights n q.1 q.2 -
        continuousRejectionPrefactor P (P.inverse (q.1 + q.2) - P.inverse q.1)| ≤
        (C / (n + 1 : ℝ)) * |P.inverse (q.1 + q.2) - P.inverse q.1| := by
  obtain ⟨S, hS, hs, hArgs⟩ := compact_spectral_arguments P J hJ hDom
  obtain ⟨C, hC, hBound⟩ := continuous_meanRejection_estimate P hr S hS hs
  exact ⟨C, hC, fun n q hq => hBound n q.1 q.2 (hDom q hq).1 (hDom q hq).2
    (hArgs q hq).1 (hArgs q hq).2⟩

/-- The estimate (3.14), uniform for small probe parameters in regimes D and C. -/
theorem continuous_meanRejection_small_probe (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hSub : I ⊆ Ioi 0) :
    ∃ kI C : ℝ, 0 < kI ∧ 0 < C ∧ (∀ lam ∈ I, kI < lam) ∧
      ∀ (n : ℕ) (lam k : ℝ), lam ∈ I → |k| < kI →
        |Real.exp (-(n + 1 : ℝ) * continuousRejectionRate P lam k) *
          Probe.meanRejectionTransform P.weights n lam k - 1| ≤ C * |k| := by
  by_cases hEmpty : I = ∅
  · subst I
    exact ⟨1, 1, zero_lt_one, zero_lt_one, by simp, by simp⟩
  obtain ⟨m, hm, hMin⟩ := hI.exists_isMinOn (nonempty_iff_ne_empty.mpr hEmpty) continuous_id.continuousOn
  have hm0 : 0 < m := hSub hm
  obtain ⟨L, hL, hLip⟩ := inverse_abs_diff_le P
  obtain ⟨ε, C₁, hε, hC₁, hPref⟩ := exists_continuousRejectionPrefactor_local_bound P
  let kI := min (m / 2) (ε / (2 * L))
  have hkI : 0 < kI := lt_min (half_pos hm0) (div_pos hε (by positivity))
  have hkm : kI ≤ m / 2 := min_le_left _ _
  let J := I ×ˢ Icc (-kI) kI
  have hJ : IsCompact J := hI.prod isCompact_Icc
  have hDom (q : ℝ × ℝ) (hq : q ∈ J) : 0 < q.1 ∧ 0 < q.1 + q.2 := by
    have h₁ : m ≤ q.1 := hMin hq.1
    exact ⟨hSub hq.1, by linarith [hq.2.1]⟩
  obtain ⟨C₂, hC₂, hBound⟩ := continuous_meanRejection_estimate_on_compact P hr J hJ hDom
  refine ⟨kI, (C₁ + C₂) * L, hkI, by positivity, ?_, fun n lam k hlam hk => ?_⟩
  · intro lam hlam
    have h := hMin hlam
    change m ≤ lam at h
    linarith
  let q := (lam, k)
  have hq : q ∈ J := ⟨hlam, ⟨(abs_lt.mp hk).1.le, (abs_lt.mp hk).2.le⟩⟩
  let δ := P.inverse (lam + k) - P.inverse lam
  have hd : |δ| ≤ L * |k| := by
    have h := hLip lam (lam + k) (hDom q hq).1 (hDom q hq).2
    simpa only [δ, add_sub_cancel_left] using h
  have hQuiet : |δ| < ε := by
    have hκ : kI * (2 * L) ≤ ε :=
      (le_div_iff₀ (mul_pos (by norm_num) hL)).mp (min_le_right _ _)
    have hLT := mul_lt_mul_of_pos_left hk hL
    nlinarith [hd, hκ, hε]
  have hErr := hBound n q hq
  let Z := Real.exp (-(n + 1 : ℝ) * continuousRejectionRate P lam k) *
    Probe.meanRejectionTransform P.weights n lam k
  have hN : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  change |Z - 1| ≤ _
  calc
    _ ≤ |Z - continuousRejectionPrefactor P δ| + |continuousRejectionPrefactor P δ - 1| := by
      rw [show Z - 1 = (Z - continuousRejectionPrefactor P δ) +
        (continuousRejectionPrefactor P δ - 1) by ring]
      exact abs_add_le _ _
    _ ≤ (C₂ / (n + 1 : ℝ)) * |δ| + C₁ * |δ| := add_le_add hErr (hPref δ hQuiet)
    _ ≤ C₂ * |δ| + C₁ * |δ| := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (div_le_self hC₂.le hN) (abs_nonneg _)) _
    _ ≤ _ := by
      rw [← add_mul, add_comm C₂ C₁, mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (by positivity)

private theorem continuousOn_continuousRejectionPrefactor (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) :
    ContinuousOn (continuousRejectionPrefactor P) (Ioo (-P.gammaMinus) P.gammaMinus) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    exact (analyticAt_continuousRejectionPrefactor_zero P).continuousAt.continuousWithinAt
  · have hFil : continuousRejectionPrefactor P =ᶠ[𝓝 x]
        fun z => FramedHankel.poleFactor P z / continuousHReal P z := by
      filter_upwards [isOpen_ne.mem_nhds h] with z hz
      exact if_neg hz
    have hH : continuousHReal P x ≠ 0 := by
      intro hh
      have hp := continuousRejectionPrefactor_pos P hr (abs_lt.mpr hx)
      simp [continuousRejectionPrefactor, h, hh] at hp
    have hD : Continuous (FramedHankel.poleFactor P) := by
      unfold FramedHankel.poleFactor
      exact ((Inhomogeneous.continuous_spectralSine _).mul
        ((Inhomogeneous.continuous_spectralSine _).comp (continuous_const.add continuous_id))).div_const _
    have hh := (hD.continuousAt.div (continuousHReal_hasDerivAt P x).continuousAt hH).tendsto
    have hh' := hh.congr' hFil.symm
    have he := hFil.eq_of_nhds
    change continuousRejectionPrefactor P x =
      (FramedHankel.poleFactor P / continuousHReal P) x at he
    rw [← he] at hh'
    exact (show ContinuousAt (continuousRejectionPrefactor P) x from hh').continuousWithinAt

/-- The normalized mean rejection transforms have positive uniform lower
and upper bounds on every compact subset of the admissible domain. -/
theorem continuous_normalizedMeanRejection_eventually_bounded (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ 0 < q.1 + q.2) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n : ℕ in atTop, ∀ q ∈ J,
      let z := Real.exp (-(n + 1 : ℝ) * continuousRejectionRate P q.1 q.2) *
        Probe.meanRejectionTransform P.weights n q.1 q.2
      l ≤ z ∧ z ≤ u := by
  by_cases hEmpty : J = ∅
  · subst J
    exact ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun _ => by simp⟩
  let δ (q : ℝ × ℝ) := P.inverse (q.1 + q.2) - P.inverse q.1
  let D := δ '' J
  have hCont : ContinuousOn δ J := by
    intro q hq
    have hA : ContinuousAt (fun r : ℝ × ℝ => P.inverse (r.1 + r.2)) q :=
      ContinuousAt.comp' (f := fun r : ℝ × ℝ => r.1 + r.2)
        (P.continuousAt_inverse (hDom q hq).2) (continuous_fst.add continuous_snd).continuousAt
    have hB : ContinuousAt (fun r : ℝ × ℝ => P.inverse r.1) q :=
      ContinuousAt.comp' (f := Prod.fst)
        (P.continuousAt_inverse (hDom q hq).1) continuous_fst.continuousAt
    exact (hA.sub hB).continuousWithinAt
  have hD : IsCompact D := hJ.image_of_continuousOn hCont
  have hSub : D ⊆ Ioo (-P.gammaMinus) P.gammaMinus := by
    rintro _ ⟨q, hq, rfl⟩
    have hξ := P.inverse_mem_open (hDom q hq).2
    have hx := P.inverse_mem_open (hDom q hq).1
    exact ⟨by unfold δ; linarith [hξ.1, hx.2], by unfold δ; linarith [hξ.2, hx.1]⟩
  have hNe : D.Nonempty := (nonempty_iff_ne_empty.mpr hEmpty).image δ
  let f := continuousRejectionPrefactor P
  have hF : ContinuousOn f D := (continuousOn_continuousRejectionPrefactor P hr).mono hSub
  obtain ⟨a, ha, hMin⟩ := hD.exists_isMinOn hNe hF
  obtain ⟨b, hb, hMax⟩ := hD.exists_isMaxOn hNe hF
  have hFA : 0 < f a := continuousRejectionPrefactor_pos P hr (abs_lt.mpr (hSub ha))
  have hFB : 0 < f b := continuousRejectionPrefactor_pos P hr (abs_lt.mpr (hSub hb))
  obtain ⟨C, hC, hErr⟩ := continuous_meanRejection_estimate_on_compact P hr J hJ hDom
  let ε := min (f a / 2) 1
  have hε : 0 < ε := lt_min (half_pos hFA) zero_lt_one
  have hSeq : Tendsto (fun n : ℕ => C * P.gammaMinus / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C * P.gammaMinus)
  refine ⟨f a / 2, f b + 1, half_pos hFA, by linarith, ?_⟩
  filter_upwards [hSeq.eventually (gt_mem_nhds hε)] with n hn q hq
  let z := Real.exp (-(n + 1 : ℝ) * continuousRejectionRate P q.1 q.2) *
    Probe.meanRejectionTransform P.weights n q.1 q.2
  have hQ : δ q ∈ D := ⟨q, hq, rfl⟩
  have hE : |z - f (δ q)| ≤ ε := by
    refine (hErr n q hq).trans ?_
    have hδ := (abs_lt.mpr (hSub hQ)).le
    calc
      _ ≤ C / (n + 1 : ℝ) * P.gammaMinus := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = C * P.gammaMinus / (n + 1 : ℝ) := by ring
      _ ≤ ε := hn.le
  have hL := (abs_le.mp hE).1
  have hU := (abs_le.mp hE).2
  have hma : f a ≤ f (δ q) := hMin hQ
  have hMb : f (δ q) ≤ f b := hMax hQ
  change f a / 2 ≤ z ∧ z ≤ f b + 1
  constructor
  · linarith [show ε ≤ f a / 2 from min_le_left _ _]
  · linarith [show ε ≤ 1 from min_le_right _ _]

end

end SixVertexJams.Spectral
