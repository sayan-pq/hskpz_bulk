import SixVertexJams.AFMeanRejectionAsymptotic
import SixVertexJams.MeanRejectionLimits

/-!
# Compact tilt and small-probe bounds in regime AF

The positive theta multiplier stays uniformly bounded, and its uniform
deviation from one at the freezing parameter is linear.
-/

open Set Filter
open scoped Topology

namespace SixVertexJams.Spectral

noncomputable section

open BoundaryTransform

theorem af_meanRejection_estimate_on_compact (P : Parameters)
    (hr : P.regime = .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ 0 < q.1 + q.2) :
    ∃ C > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, ∀ q ∈ J,
      |Real.exp (-(n + 1 : ℝ) * afRejectionRate P q.1 q.2) *
        Probe.meanRejectionTransform P.weights n q.1 q.2 -
        afRejectionLeading P (n + 1) (P.inverse (q.1 + q.2) - P.inverse q.1)| ≤
        (C * r ^ (2 * (n + 1))) * |P.inverse (q.1 + q.2) - P.inverse q.1| := by
  obtain ⟨S, hS, hs, hArgs⟩ := compact_spectral_arguments P J hJ hDom
  obtain ⟨C, hC, r, hR, hBound⟩ := af_meanRejection_estimate P hr S hS hs
  exact ⟨C, hC, r, hR, fun n q hq => hBound n q.1 q.2 (hDom q hq).1 (hDom q hq).2
    (hArgs q hq).1 (hArgs q hq).2⟩

private theorem exists_afRejectionLeading_local_bound (P : Parameters) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ, |x| < ε →
      |afRejectionLeading P n x - 1| ≤ C * |x| := by
  obtain ⟨ε, A, hε, hA, hPref⟩ := exists_local_sub_one_le
    (by simp [afRejectionPrefactor]) (analyticAt_afRejectionPrefactor_zero P)
  obtain ⟨B, hB, hTheta⟩ := afThetaReal_uniform_sub_one_le P
  obtain ⟨l, u, hl, hΘ⟩ := afThetaReal_uniform_bounds P
  have hu : 0 < u := hl.trans_le ((hΘ 0 0).1.trans (hΘ 0 0).2)
  refine ⟨ε, A * u + B, hε, add_pos_of_pos_of_nonneg (mul_pos hA hu) hB, fun n x hx => ?_⟩
  let f := afRejectionPrefactor P x
  let t := afThetaReal P n x
  have ht : 0 < t := hl.trans_le (hΘ n x).1
  change |f * t - 1| ≤ (A * u + B) * |x|
  rw [show f * t - 1 = (f - 1) * t + (t - 1) by ring]
  calc
    _ ≤ |(f - 1) * t| + |t - 1| := abs_add_le _ _
    _ ≤ (A * |x|) * u + B * |x| := by
      rw [abs_mul, abs_of_pos ht]
      exact add_le_add (mul_le_mul (hPref x hx) (hΘ n x).2 ht.le (by positivity)) (hTheta n x)
    _ = _ := by ring

/-- The AF small-probe estimate (3.14) with one constant for all degrees. -/
theorem af_meanRejection_small_probe (P : Parameters)
    (hr : P.regime = .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hSub : I ⊆ Ioi 0) :
    ∃ kI C : ℝ, 0 < kI ∧ 0 < C ∧ (∀ lam ∈ I, kI < lam) ∧
      ∀ (n : ℕ) (lam k : ℝ), lam ∈ I → |k| < kI →
        |Real.exp (-(n + 1 : ℝ) * afRejectionRate P lam k) *
          Probe.meanRejectionTransform P.weights n lam k - 1| ≤ C * |k| := by
  by_cases hEmpty : I = ∅
  · subst I
    exact ⟨1, 1, zero_lt_one, zero_lt_one, by simp, by simp⟩
  obtain ⟨m, hm, hMin⟩ := hI.exists_isMinOn (nonempty_iff_ne_empty.mpr hEmpty) continuous_id.continuousOn
  have hm0 : 0 < m := hSub hm
  obtain ⟨L, hL, hLip⟩ := inverse_abs_diff_le P
  obtain ⟨ε, C₁, hε, hC₁, hPref⟩ := exists_afRejectionLeading_local_bound P
  let kI := min (m / 2) (ε / (2 * L))
  have hkI : 0 < kI := lt_min (half_pos hm0) (div_pos hε (by positivity))
  have hkm : kI ≤ m / 2 := min_le_left _ _
  let J := I ×ˢ Icc (-kI) kI
  have hJ : IsCompact J := hI.prod isCompact_Icc
  have hDom (q : ℝ × ℝ) (hq : q ∈ J) : 0 < q.1 ∧ 0 < q.1 + q.2 := by
    have h₁ : m ≤ q.1 := hMin hq.1
    exact ⟨hSub hq.1, by linarith [hq.2.1]⟩
  obtain ⟨C₂, hC₂, r, hr', hBound⟩ := af_meanRejection_estimate_on_compact P hr J hJ hDom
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
  let Z := Real.exp (-(n + 1 : ℝ) * afRejectionRate P lam k) *
    Probe.meanRejectionTransform P.weights n lam k
  let J₀ := afRejectionLeading P (n + 1) δ
  change |Z - 1| ≤ _
  calc
    _ ≤ |Z - J₀| + |J₀ - 1| := by
      rw [show Z - 1 = (Z - J₀) + (J₀ - 1) by ring]
      exact abs_add_le _ _
    _ ≤ (C₂ * r ^ (2 * (n + 1))) * |δ| + C₁ * |δ| :=
      add_le_add hErr (hPref (n + 1) δ hQuiet)
    _ ≤ C₂ * |δ| + C₁ * |δ| := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC₂.le (pow_le_one₀ hr'.1.le hr'.2.le)) (abs_nonneg _)) _
    _ ≤ _ := by
      rw [← add_mul, add_comm C₂ C₁, mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (by positivity)

private theorem continuousOn_afRejectionPrefactor (P : Parameters)
    (hr : P.regime = .antiferroelectric) :
    ContinuousOn (afRejectionPrefactor P) (Ioo (-P.gammaMinus) P.gammaMinus) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    exact (analyticAt_afRejectionPrefactor_zero P).continuousAt.continuousWithinAt
  · have hFil : afRejectionPrefactor P =ᶠ[𝓝 x]
        fun z => FramedHankel.poleFactor P z / afHReal P z := by
      filter_upwards [isOpen_ne.mem_nhds h] with z hz
      exact if_neg hz
    have hH : afHReal P x ≠ 0 := by
      intro hh
      have hp := afRejectionPrefactor_pos P hr (abs_lt.mpr hx)
      simp [afRejectionPrefactor, h, hh] at hp
    have hD : Continuous (FramedHankel.poleFactor P) := by
      unfold FramedHankel.poleFactor
      exact ((Inhomogeneous.continuous_spectralSine _).mul
        ((Inhomogeneous.continuous_spectralSine _).comp (continuous_const.add continuous_id))).div_const _
    have hh := (hD.continuousAt.div (continuous_afHReal P).continuousAt hH).tendsto
    have hh' := hh.congr' hFil.symm
    have he := hFil.eq_of_nhds
    change afRejectionPrefactor P x = (FramedHankel.poleFactor P / afHReal P) x at he
    rw [← he] at hh'
    exact (show ContinuousAt (afRejectionPrefactor P) x from hh').continuousWithinAt

/-- The positive leading term of (3.13) stays uniformly bounded on compact probe domains. -/
theorem afRejectionLeading_uniform_bounds_on_compact (P : Parameters)
    (hr : P.regime = .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ 0 < q.1 + q.2) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ n : ℕ, ∀ q ∈ J,
      let δ := P.inverse (q.1 + q.2) - P.inverse q.1
      l ≤ afRejectionLeading P n δ ∧ afRejectionLeading P n δ ≤ u := by
  by_cases hEmpty : J = ∅
  · subst J
    exact ⟨1, 1, zero_lt_one, zero_lt_one, by simp⟩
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
  let f := afRejectionPrefactor P
  have hF : ContinuousOn f D := (continuousOn_afRejectionPrefactor P hr).mono hSub
  obtain ⟨a, ha, hMin⟩ := hD.exists_isMinOn hNe hF
  obtain ⟨b, hb, hMax⟩ := hD.exists_isMaxOn hNe hF
  have hFA : 0 < f a := afRejectionPrefactor_pos P hr (abs_lt.mpr (hSub ha))
  have hFB : 0 < f b := afRejectionPrefactor_pos P hr (abs_lt.mpr (hSub hb))
  obtain ⟨l, u, hl, hTheta⟩ := afThetaReal_uniform_bounds P
  have hu : 0 < u := hl.trans_le ((hTheta 0 0).1.trans (hTheta 0 0).2)
  refine ⟨f a * l, f b * u, mul_pos hFA hl, mul_pos hFB hu, fun n q hq => ?_⟩
  have hQ : δ q ∈ D := ⟨q, hq, rfl⟩
  have hMin' : f a ≤ f (δ q) := hMin hQ
  have hMax' : f (δ q) ≤ f b := hMax hQ
  obtain ⟨hThetaL, hThetaU⟩ := hTheta n (δ q)
  dsimp only
  change f a * l ≤ f (δ q) * afThetaReal P n (δ q) ∧
    f (δ q) * afThetaReal P n (δ q) ≤ f b * u
  exact ⟨mul_le_mul hMin' hThetaL hl.le (hFA.trans_le hMin').le,
    mul_le_mul hMax' hThetaU (hl.trans_le hThetaL).le hFB.le⟩

theorem af_normalizedMeanRejection_eventually_bounded (P : Parameters)
    (hr : P.regime = .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ 0 < q.1 + q.2) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n : ℕ in atTop, ∀ q ∈ J,
      let z := Real.exp (-(n + 1 : ℝ) * afRejectionRate P q.1 q.2) *
        Probe.meanRejectionTransform P.weights n q.1 q.2
      l ≤ z ∧ z ≤ u := by
  obtain ⟨l, u, hl, hu, hBounds⟩ := afRejectionLeading_uniform_bounds_on_compact P hr J hJ hDom
  obtain ⟨A, hA, r, hr', hErr⟩ := af_meanRejection_estimate_on_compact P hr J hJ hDom
  let ε := min (l / 2) 1
  have hε : 0 < ε := lt_min (half_pos hl) zero_lt_one
  have hSeq : Tendsto (fun n : ℕ => (A * P.gammaMinus) * r ^ (2 * (n + 1))) atTop (𝓝 0) :=
    (tendsto_exponential_error_rate (A * P.gammaMinus) hr').comp (tendsto_add_atTop_nat 1)
  refine ⟨l / 2, u + 1, half_pos hl, by positivity, ?_⟩
  filter_upwards [hSeq.eventually_lt_const hε] with n hn q hq
  let δ := P.inverse (q.1 + q.2) - P.inverse q.1
  let f := afRejectionLeading P (n + 1) δ
  let z := Real.exp (-(n + 1 : ℝ) * afRejectionRate P q.1 q.2) *
    Probe.meanRejectionTransform P.weights n q.1 q.2
  have hδ : |δ| < P.gammaMinus := by
    have hξ := P.inverse_mem_open (hDom q hq).2
    have hx := P.inverse_mem_open (hDom q hq).1
    have hξ0 := hξ.1
    have hx0 := hx.1
    unfold δ
    rw [abs_lt]
    constructor <;> linarith [hξ.2, hx.2]
  have hE : |z - f| ≤ ε := by
    refine (hErr n q hq).trans ?_
    calc
      _ ≤ (A * r ^ (2 * (n + 1))) * P.gammaMinus :=
        mul_le_mul_of_nonneg_left hδ.le (mul_nonneg hA.le (pow_nonneg hr'.1.le _))
      _ = (A * P.gammaMinus) * r ^ (2 * (n + 1)) := by ring
      _ ≤ ε := hn.le
  have hL := (abs_le.mp hE).1
  have hU := (abs_le.mp hE).2
  obtain ⟨hLo, hHi⟩ := hBounds (n + 1) q hq
  change l ≤ f at hLo
  change f ≤ u at hHi
  change l / 2 ≤ z ∧ z ≤ u + 1
  constructor
  · linarith [show ε ≤ l / 2 from min_le_left _ _]
  · linarith [show ε ≤ 1 from min_le_right _ _]

private theorem meanRejection_log_rate_of_bounds (P : Parameters) (J : Set (ℝ × ℝ))
    (rate : ℝ × ℝ → ℝ) {l u : ℝ} (hl : 0 < l)
    (hBounds : ∀ᶠ n : ℕ in atTop, ∀ q ∈ J,
      let z := Real.exp (-(n + 1 : ℝ) * rate q) *
        Probe.meanRejectionTransform P.weights n q.1 q.2
      l ≤ z ∧ z ≤ u) :
    TendstoUniformlyOn (fun n q => Real.log (Probe.meanRejectionTransform P.weights n q.1 q.2) /
      (n + 1 : ℝ)) rate atTop J := by
  let L := max |Real.log l| |Real.log u|
  have hR : Tendsto (fun n : ℕ => L / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat L).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hBounds, hR.eventually_lt_const hε] with n hn hN q hq
  let z := Real.exp (-(n + 1 : ℝ) * rate q) *
    Probe.meanRejectionTransform P.weights n q.1 q.2
  obtain ⟨hLo, hHi⟩ := hn q hq
  have hz : 0 < z := hl.trans_le hLo
  have hm : 0 < Probe.meanRejectionTransform P.weights n q.1 q.2 :=
    pos_of_mul_pos_right hz (Real.exp_pos _).le
  have hN' : 0 < (n + 1 : ℝ) := by positivity
  have hEq : Real.log (Probe.meanRejectionTransform P.weights n q.1 q.2) / (n + 1 : ℝ) - rate q =
      Real.log z / (n + 1 : ℝ) := by
    unfold z
    rw [Real.log_mul (Real.exp_ne_zero _) hm.ne', Real.log_exp]
    field_simp
    ring
  rw [Real.dist_eq, abs_sub_comm, hEq, abs_div, abs_of_pos hN']
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right _ hN'.le) hN
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (Real.log_le_log hl hLo))
  · exact (Real.log_le_log hz hHi).trans ((le_abs_self _).trans (le_max_right _ _))

/-- The logarithmic conclusion of Theorem 3.10 in regime AF. -/
theorem tendstoUniformlyOn_af_logMeanRejection (P : Parameters)
    (hr : P.regime = .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ 0 < q.1 + q.2) :
    TendstoUniformlyOn (fun n q => Real.log (Probe.meanRejectionTransform P.weights n q.1 q.2) /
      (n + 1 : ℝ)) (fun q => afRejectionRate P q.1 q.2) atTop J := by
  obtain ⟨l, u, hl, _, hBounds⟩ := af_normalizedMeanRejection_eventually_bounded P hr J hJ hDom
  exact meanRejection_log_rate_of_bounds P J _ hl hBounds

/-- The logarithmic conclusion of Theorem 3.10 in regimes D and C. -/
theorem tendstoUniformlyOn_continuous_logMeanRejection (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) (J : Set (ℝ × ℝ)) (hJ : IsCompact J)
    (hDom : ∀ q ∈ J, 0 < q.1 ∧ 0 < q.1 + q.2) :
    TendstoUniformlyOn (fun n q => Real.log (Probe.meanRejectionTransform P.weights n q.1 q.2) /
      (n + 1 : ℝ)) (fun q => continuousRejectionRate P q.1 q.2) atTop J := by
  obtain ⟨l, u, hl, _, hBounds⟩ := continuous_normalizedMeanRejection_eventually_bounded P hr J hJ hDom
  exact meanRejection_log_rate_of_bounds P J _ hl hBounds

end

end SixVertexJams.Spectral
