import SixVertexJams.PhaseExpansion

/-!
# Parabolic scaling of the arctic graph

The local arctic graph is analytic. Its quadratic term and the two scale
identities give the deterministic parabolic approximation (3.24).
-/

namespace SixVertexJams.Spectral

open Set Filter
open scoped Topology

noncomputable section

private theorem analyticAt_inverse_of_local_right_inverse {f g : ℝ → ℝ} {x y : ℝ}
    (hf : AnalyticAt ℝ f x) (hd : deriv f x ≠ 0) (hfx : f x = y) (hg : g y = x)
    (hcont : ContinuousAt g y) (hinv : ∀ᶠ z in 𝓝 y, f (g z) = z) :
    AnalyticAt ℝ g y := by
  have hStrict : HasStrictDerivAt f (deriv f x) x := by
    obtain ⟨p, hp⟩ := hf
    exact hp.hasStrictDerivAt.hasDerivAt.deriv ▸ hp.hasStrictDerivAt
  let i : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (deriv f x) hd)
  have hi : (i : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f x) := by
    apply ContinuousLinearMap.ext
    intro t
    simp [i, Units.smul_def, smul_eq_mul, mul_comm]
  have hS : HasStrictFDerivAt f (i : ℝ →L[ℝ] ℝ) x := by
    rw [hi]
    exact hStrict.hasStrictFDerivAt
  let E := hS.toOpenPartialHomeomorph f
  have hE : (E : ℝ → ℝ) = f := hS.toOpenPartialHomeomorph_coe
  have hSrc : x ∈ E.source := hS.mem_toOpenPartialHomeomorph_source
  have hEy : E x = y := (congrFun hE x).trans hfx
  have hEDeriv : fderiv ℝ (E : ℝ → ℝ) x = i := by
    rw [hE]
    exact hS.hasFDerivAt.fderiv
  have hA := E.analyticAt_symm' hSrc (by rw [hE]; exact hf) hEDeriv
  rw [hEy] at hA
  apply hA.congr
  have hsource : ∀ᶠ z in 𝓝 y, g z ∈ E.source := by
    apply hcont (E.open_source.mem_nhds _)
    rwa [hg]
  filter_upwards [hinv, hsource] with z hzz hz
  have hEq := E.left_inv hz
  rwa [show E (g z) = z from (congrFun hE (g z)).trans hzz] at hEq

theorem analyticAt_curveHeightAtTilt (P : Parameters) {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (curveHeightAtTilt P) u := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hF₁ (v : ℝ) (hv : 0 < v) : AnalyticAt ℝ (secantMeanAtTilt P) v := by
    apply (analyticAt_arcticBoundaryFreeEnergy P hv).deriv.congr
    filter_upwards [Ioi_mem_nhds hv] with w hw
    exact (hasDerivAt_arcticBoundaryFreeEnergy P hw).deriv
  have hF₂ : AnalyticAt ℝ (secantMeanDerivativeAtTilt P) u := by
    apply (hF₁ u hu).deriv.congr
    filter_upwards [Ioi_mem_nhds hu] with w hw
    exact (hasDerivAt_secantMeanAtTilt P hw).deriv
  have hν : AnalyticAt ℝ (rowVariance q) u := by
    apply (analyticAt_rowEnergy hq hu).deriv.deriv.congr
    filter_upwards [Ioi_mem_nhds hu] with w hw
    exact deriv_deriv_rowEnergy hq hw
  apply (hF₂.div hν (rowVariance_pos hq hu).ne').congr
  filter_upwards [Ioi_mem_nhds hu] with w hw
  exact (curveHeightAtTilt_eq_arcticHeight P hw).symm

theorem analyticAt_curveAbscissaAtTilt (P : Parameters) {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (curveAbscissaAtTilt P) u := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hF₁ : AnalyticAt ℝ (secantMeanAtTilt P) u := by
    apply (analyticAt_arcticBoundaryFreeEnergy P hu).deriv.congr
    filter_upwards [Ioi_mem_nhds hu] with w hw
    exact (hasDerivAt_arcticBoundaryFreeEnergy P hw).deriv
  have hv : AnalyticAt ℝ (rowSlope q) u := by
    apply (analyticAt_rowEnergy hq hu).deriv.neg.congr
    filter_upwards [Ioi_mem_nhds hu] with w hw
    simp only [Pi.neg_apply, deriv_rowEnergy hq hw, neg_neg]
  apply (hF₁.add (hv.mul (analyticAt_curveHeightAtTilt P hu))).congr
  filter_upwards [Ioi_mem_nhds hu] with w hw
  simp only [curveAbscissaAtTilt_eq_arcticAbscissa P hw, arcticAbscissa, tangentLine,
    ← curveHeightAtTilt_eq_arcticHeight P hw, Pi.add_apply, Pi.mul_apply]
  rfl

theorem analyticAt_arcticGraph (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    AnalyticAt ℝ (arcticGraph P) y := by
  have hl := curveTiltAtHeight_pos P hy
  have hOpen : IsOpen (arcticHeightRange P) := isOpen_Ioo
  have hI : AnalyticAt ℝ (curveTiltAtHeight P) y :=
    analyticAt_inverse_of_local_right_inverse (analyticAt_curveHeightAtTilt P hl)
      (deriv_curveHeightAtTilt_pos P hl).ne' (curveHeightAtTilt_curveTiltAtHeight P hy) rfl
      ((continuousOn_curveTiltAtHeight P).continuousAt (hOpen.mem_nhds hy))
      ((hOpen.eventually_mem hy).mono fun _ hz => curveHeightAtTilt_curveTiltAtHeight P hz)
  exact (analyticAt_curveAbscissaAtTilt P hl).comp hI

/-- The horizontal scale τ = y′ / χ of (1.11). -/
def arcticTimeScale (P : Parameters) (u : ℝ) : ℝ :=
  deriv (curveHeightAtTilt P) u / arcticPhaseScale P u

theorem arcticPhaseScale_pos (P : Parameters) {u : ℝ} (hu : 0 < u) :
    0 < arcticPhaseScale P u := by
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hbase : 0 < rowVariance ((P.weights.c / P.weights.b) ^ 2) u *
      deriv (curveHeightAtTilt P) u / 2 :=
    div_pos (mul_pos (rowVariance_pos hq hu) (deriv_curveHeightAtTilt_pos P hu)) (by norm_num)
  exact Real.rpow_pos_of_pos hbase _

theorem arcticTimeScale_pos (P : Parameters) {u : ℝ} (hu : 0 < u) :
    0 < arcticTimeScale P u :=
  div_pos (deriv_curveHeightAtTilt_pos P hu) (arcticPhaseScale_pos P hu)

theorem continuousAt_arcticPhaseScale (P : Parameters) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (arcticPhaseScale P) u := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hν := (differentiableAt_rowVariance hq hu).continuousAt
  have hy := (analyticAt_curveHeightAtTilt P hu).deriv.continuousAt
  exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 : ℝ)⁻¹)).continuousAt.comp
    ((hν.mul hy).div_const 2)

theorem continuousAt_arcticTimeScale (P : Parameters) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (arcticTimeScale P) u :=
  (analyticAt_curveHeightAtTilt P hu).deriv.continuousAt.div (continuousAt_arcticPhaseScale P hu)
    (arcticPhaseScale_pos P hu).ne'

/-- The actual scales solve (3.23) at each interior point. -/
theorem arcticPhase_scales (P : Parameters) {u : ℝ} (hu : 0 < u) :
    rowVariance ((P.weights.c / P.weights.b) ^ 2) u * arcticTimeScale P u =
      2 * arcticPhaseScale P u ^ 2 ∧
    iteratedDeriv 2 (arcticGraph P) (curveHeightAtTilt P u) * arcticTimeScale P u ^ 2 /
      (2 * arcticPhaseScale P u) = -1 := by
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hdy := deriv_curveHeightAtTilt_pos P hu
  have hy := curveHeightAtTilt_mem_range P hu
  have hGraph := (hasDerivAt_deriv_arcticGraph P hy).deriv
  rw [curveTiltAtHeight_curveHeightAtTilt P hu] at hGraph
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hGraph, neg_div]
  exact (arctic_scales_iff hdy (arcticPhaseScale_pos P hu)).2
    ⟨arcticCubicScale_cube hq hu hdy.le, rfl⟩

/-- The uniform parabolic estimate (3.24), with the small parameter
`ε = N ^ (-1 / 3)`. The height is in the physical graph domain. -/
theorem arcticGraph_parabolic_uniform (P : Parameters) {a b R : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ u ∈ Icc a b, ∀ t : ℝ, |t| ≤ R → ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        let y := curveHeightAtTilt P u
        let s := arcticTimeScale P u * ε * t
        y + s ∈ arcticHeightRange P ∧
        |(arcticGraph P (y + s) - curveAbscissaAtTilt P u - stepMean P.weights u * s) /
            (arcticPhaseScale P u * ε ^ 2) + t ^ 2| ≤ C * ε := by
  let Y := curveHeightAtTilt P
  let g := arcticGraph P
  let H := 1 - lowerEndpointAbscissa P
  have hb : 0 < b := ha.trans_le hab
  have hYa := curveHeightAtTilt_mem_range P ha
  have hYb := curveHeightAtTilt_mem_range P hb
  let A := Y a / 2
  let B := (Y b + H) / 2
  have hmono := (curveHeightAtTilt_strictMonoOn P).monotoneOn
  have hA : 0 < A := half_pos hYa.1
  have hB : B < H := by dsimp [B, H, Y]; linarith [hYb.2]
  have hAB : A < B := by dsimp [A, B, H, Y]; linarith [hmono ha hb hab, hYa.1, hYb.2]
  have hI : Icc A B ⊆ arcticHeightRange P :=
    fun _ hy => ⟨hA.trans_le hy.1, hy.2.trans_lt hB⟩
  have hg (y : ℝ) (hy : y ∈ Icc A B) (n : WithTop ℕ∞) : ContDiffAt ℝ n g y :=
    (analyticAt_arcticGraph P (hI hy)).contDiffAt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_iteratedDeriv_on_Icc hAB 3 (fun y hy => hg y hy _)).abs
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans
    (hM (mem_image_of_mem (fun z => |iteratedDeriv 3 g z|) (left_mem_Icc.mpr hAB.le)))
  have hχc : ContinuousOn (arcticPhaseScale P) (Icc a b) :=
    fun u hu => (continuousAt_arcticPhaseScale P (ha.trans_le hu.1)).continuousWithinAt
  have hτc : ContinuousOn (arcticTimeScale P) (Icc a b) :=
    fun u hu => (continuousAt_arcticTimeScale P (ha.trans_le hu.1)).continuousWithinAt
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  obtain ⟨u₀, hu₀, hχmin⟩ := isCompact_Icc.exists_isMinOn hne hχc
  obtain ⟨u₁, hu₁, hτmax⟩ := isCompact_Icc.exists_isMaxOn hne hτc
  let c := arcticPhaseScale P u₀
  let T := arcticTimeScale P u₁ + 1
  let K := T * (R + 1)
  have hc : 0 < c := arcticPhaseScale_pos P (ha.trans_le hu₀.1)
  have hT : 0 < T := by
    dsimp [T]
    linarith [arcticTimeScale_pos P (ha.trans_le hu₁.1)]
  have hK : 0 < K := mul_pos hT (by positivity)
  have hmargin : 0 < B - Y b := by dsimp [B, H, Y]; linarith [hYb.2]
  let δ := min A (B - Y b) / K
  have hδ : 0 < δ := div_pos (lt_min hA hmargin) hK
  refine ⟨(M + 1) * K ^ 3 / c, δ, by positivity, hδ, ?_⟩
  intro u hu t ht ε hε hεδ
  let y := Y u
  let τ := arcticTimeScale P u
  let χ := arcticPhaseScale P u
  let d := τ * ε * t
  have hup : 0 < u := ha.trans_le hu.1
  have hχ : 0 < χ := arcticPhaseScale_pos P hup
  have hτ : 0 < τ := arcticTimeScale_pos P hup
  have hcle : c ≤ χ := hχmin hu
  have hτle : τ ≤ T := (hτmax hu).trans (le_add_of_nonneg_right (by norm_num))
  have hd : |d| ≤ K * ε := by
    rw [show d = τ * ε * t from rfl, abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hε]
    calc
      τ * ε * |t| ≤ T * ε * (R + 1) := by gcongr; linarith
      _ = K * ε := by dsimp [K]; ring
  have hsmall : K * ε ≤ min A (B - Y b) := by
    have h := (le_div_iff₀ hK).mp hεδ
    rwa [mul_comm] at h
  have hy0 : Y a ≤ y := hmono ha hup hu.1
  have hy1 : y ≤ Y b := hmono hup hb hu.2
  have hy : y ∈ Icc A B := ⟨by dsimp [A] at *; linarith, hy1.trans (by linarith)⟩
  have hyd : y + d ∈ Icc A B := by
    have hd₀ := (abs_le.mp (hd.trans (hsmall.trans (min_le_left _ _)))).1
    have hd₁ := (abs_le.mp (hd.trans (hsmall.trans (min_le_right _ _)))).2
    exact ⟨by dsimp [A] at *; linarith, by linarith⟩
  refine ⟨hI hyd, ?_⟩
  have hD : 0 < χ * ε ^ 2 := mul_pos hχ (by positivity)
  have hderiv : iteratedDeriv 1 g y = stepMean P.weights u := by
    rw [iteratedDeriv_one, (hasDerivAt_arcticGraph P (hI hy)).deriv,
      show curveTiltAtHeight P y = u from curveTiltAtHeight_curveHeightAtTilt P hup]
  have hquad := (arcticPhase_scales P hup).2
  change iteratedDeriv 2 g y * τ ^ 2 / (2 * χ) = -1 at hquad
  have hquad' := (div_eq_iff (by positivity : 2 * χ ≠ 0)).mp hquad
  have hquad'' : iteratedDeriv 2 g y * d ^ 2 / 2 = -(χ * ε ^ 2) * t ^ 2 := by
    dsimp [d]
    linear_combination (ε ^ 2 * t ^ 2 / 2) * hquad'
  have htaylor := abs_taylor_remainder_Icc (n := 2) (M := M + 1)
    hAB hy hyd (fun z hz => hg z hz _)
    (fun z hz => (hM (mem_image_of_mem (fun w => |iteratedDeriv 3 g w|) hz)).trans (by linarith))
  rw [show y + d - y = d by ring] at htaylor
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_zero, hderiv] at htaylor
  have herr : |g (y + d) - g y - stepMean P.weights u * d + (χ * ε ^ 2) * t ^ 2| ≤
      (M + 1) * |d| ^ 3 := by
    convert htaylor using 2
    have h := hquad''
    ring_nf at h ⊢
    linarith
  have hd3 : |d| ^ 3 ≤ K ^ 3 * ε ^ 3 := by
    rw [← mul_pow]
    gcongr
  change |(g (y + d) - curveAbscissaAtTilt P u - stepMean P.weights u * d) /
      (χ * ε ^ 2) + t ^ 2| ≤ _
  rw [← arcticGraph_curveHeightAtTilt P hup]
  change |(g (y + d) - g y - stepMean P.weights u * d) / (χ * ε ^ 2) + t ^ 2| ≤ _
  rw [show (g (y + d) - g y - stepMean P.weights u * d) / (χ * ε ^ 2) + t ^ 2 =
    (g (y + d) - g y - stepMean P.weights u * d + (χ * ε ^ 2) * t ^ 2) / (χ * ε ^ 2) by
      field_simp [hD.ne']]
  rw [abs_div, abs_of_pos hD]
  calc
    _ ≤ ((M + 1) * |d| ^ 3) / (χ * ε ^ 2) := div_le_div_of_nonneg_right herr hD.le
    _ ≤ ((M + 1) * (K ^ 3 * ε ^ 3)) / (χ * ε ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd3 (by positivity)) hD.le
    _ ≤ ((M + 1) * (K ^ 3 * ε ^ 3)) / (c * ε ^ 2) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos hc (by positivity)) (mul_le_mul_of_nonneg_right hcle (by positivity))
    _ = _ := by field_simp [hε.ne', hc.ne']

/-- The normalization of (3.24) written in terms of system size. -/
theorem arcticGraph_parabolic_uniform_size (P : Parameters) {a b R : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R) :
    ∃ C N₀ : ℝ, 0 < C ∧ 0 < N₀ ∧
      ∀ u ∈ Icc a b, ∀ t : ℝ, |t| ≤ R → ∀ N : ℝ, N₀ ≤ N →
        let y := curveHeightAtTilt P u
        let χ := arcticPhaseScale P u
        let τ := arcticTimeScale P u
        let yₜ := y + τ * N ^ (-(1 / 3 : ℝ)) * t
        yₜ ∈ arcticHeightRange P ∧
          |(N * arcticGraph P yₜ - N * curveAbscissaAtTilt P u -
            stepMean P.weights u * τ * N ^ (2 / 3 : ℝ) * t) / (χ * N ^ (1 / 3 : ℝ)) + t ^ 2| ≤
            C * N ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := arcticGraph_parabolic_uniform P ha hab hR
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  refine ⟨C, (δ⁻¹) ^ 3, hC, by positivity, ?_⟩
  intro u hu t ht N hN
  have hNp : 0 < N := (pow_pos hδi 3).trans_le hN
  let m := N ^ (1 / 3 : ℝ)
  have hm : 0 < m := Real.rpow_pos_of_pos hNp _
  have hm₃ : m ^ 3 = N := by
    simpa only [m, one_div] using Real.rpow_inv_natCast_pow hNp.le (n := 3) (by decide)
  have hm₂ : N ^ (2 / 3 : ℝ) = m ^ 2 := by
    change N ^ (2 / 3 : ℝ) = (N ^ (1 / 3 : ℝ)) ^ (2 : ℕ)
    rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num,
      Real.rpow_mul_natCast hNp.le]
  have hm₁ : N ^ (-(1 / 3 : ℝ)) = m⁻¹ := Real.rpow_neg hNp.le _
  have hε : m⁻¹ ≤ δ := by
    have hle : δ⁻¹ ≤ m := by
      by_contra! hlt
      have : m ^ 3 < (δ⁻¹) ^ 3 := pow_lt_pow_left₀ hlt hm.le (by decide)
      rw [hm₃] at this
      exact (not_lt_of_ge hN) this
    simpa only [inv_inv] using (inv_anti₀ hδi hle)
  obtain ⟨hy, herror⟩ := h u hu t ht m⁻¹ (inv_pos.mpr hm) hε
  let y := curveHeightAtTilt P u
  let χ := arcticPhaseScale P u
  let τ := arcticTimeScale P u
  let yₜ := y + τ * m⁻¹ * t
  let G := arcticGraph P yₜ
  let X := curveAbscissaAtTilt P u
  let v := stepMean P.weights u
  have hχ := arcticPhaseScale_pos P (ha.trans_le hu.1)
  dsimp only
  rw [hm₁, hm₂]
  change yₜ ∈ arcticHeightRange P ∧
    |(N * G - N * X - v * τ * m ^ 2 * t) / (χ * m) + t ^ 2| ≤ C * m⁻¹
  refine ⟨hy, ?_⟩
  have hnorm : (N * G - N * X - v * τ * m ^ 2 * t) / (χ * m) =
      (G - X - v * (τ * m⁻¹ * t)) / (χ * (m⁻¹) ^ 2) := by
    rw [← hm₃]
    field_simp [hm.ne', hχ.ne']
  rw [hnorm]
  exact herror

end

end SixVertexJams.Spectral
