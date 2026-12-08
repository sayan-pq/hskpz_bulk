import SixVertexJams.TangentRate
import SixVertexJams.ParabolicScaling

/-!
# The edge expansion of the upper-tail rate

The tangent equation brackets each of the two roots of a small excess at
distance of order its square root. The phase derivative makes the error of
replacing the roots by their symmetric quadratic approximations fifth
order in that square root.
-/

namespace SixVertexJams.Spectral

open Set Filter
open scoped Topology

noncomputable section

theorem analyticAt_tangentAtTilt (P : Parameters) (y : ℝ) {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (tangentAtTilt P y) u := by
  have h := (analyticAt_secantMeanAtTilt P hu).add
    ((analyticAt_stepMean P.weights hu).mul (analyticAt_const (v := y)))
  exact h

private theorem iteratedDeriv_tangentAtTilt_two (P : Parameters) {u : ℝ} (hu : 0 < u) :
    iteratedDeriv 2 (tangentAtTilt P (curveHeightAtTilt P u)) u =
      2 * arcticPhaseScale P u ^ 3 := by
  let y := curveHeightAtTilt P u
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let f := fun w => rowVariance q w * (curveHeightAtTilt P w - y)
  have hEq : deriv (tangentAtTilt P y) =ᶠ[𝓝 u] f := by
    filter_upwards [Ioi_mem_nhds hu] with w hw
    exact (hasDerivAt_tangentAtTilt P y hw).deriv
  obtain ⟨d, hd, hY, _⟩ := curveAtTilt_derivatives P hu
  have hV := (differentiableAt_rowVariance hq hu).hasDerivAt
  have hf : HasDerivAt f (rowVariance q u * d) u := by
    simpa only [y, sub_self, mul_zero, zero_add] using hV.fun_mul (hY.sub_const y)
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hf.congr_of_eventuallyEq hEq).deriv, ← hY.deriv]
  rw [show arcticPhaseScale P u ^ 3 =
    rowVariance q u * deriv (curveHeightAtTilt P) u / 2 from
      arcticCubicScale_cube hq hu (deriv_curveHeightAtTilt_pos P hu).le]
  ring

/-- Uniform quadratic approximation of the tangent at its unique minimum. -/
theorem tangentAtTilt_uniform_quadratic (P : Parameters) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
      ∀ u ∈ Icc a b, ∀ t : ℝ, |t| ≤ δ → 0 < u + t ∧
        |tangentAtTilt P (curveHeightAtTilt P u) (u + t) - curveAbscissaAtTilt P u -
            arcticPhaseScale P u ^ 3 * t ^ 2| ≤ B * |t| ^ 3 := by
  let δ := min (a / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have ha' : 0 < a / 2 := by positivity
  have hab' : a / 2 < b + 1 := by linarith
  let F := secantMeanAtTilt P
  let v := stepMean P.weights
  have hF (w : ℝ) (hw : w ∈ Icc (a / 2) (b + 1)) : ContDiffAt ℝ 3 F w :=
    (analyticAt_secantMeanAtTilt P (ha'.trans_le hw.1)).contDiffAt
  have hv (w : ℝ) (hw : w ∈ Icc (a / 2) (b + 1)) : ContDiffAt ℝ 3 v w :=
    (analyticAt_stepMean P.weights (ha'.trans_le hw.1)).contDiffAt
  obtain ⟨MF, hMF⟩ := isCompact_Icc.bddAbove_image (continuousOn_iteratedDeriv_on_Icc hab' 3 hF).abs
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.bddAbove_image (continuousOn_iteratedDeriv_on_Icc hab' 3 hv).abs
  have hs : a / 2 ∈ Icc (a / 2) (b + 1) := left_mem_Icc.mpr hab'.le
  have hMF₀ := (abs_nonneg _).trans
    (hMF (mem_image_of_mem (fun w => |iteratedDeriv 3 F w|) hs))
  have hMv₀ := (abs_nonneg _).trans
    (hMv (mem_image_of_mem (fun w => |iteratedDeriv 3 v w|) hs))
  refine ⟨MF + Mv + 1, δ, by positivity, hδ, ?_⟩
  intro u hu t ht
  let y := curveHeightAtTilt P u
  let L := tangentAtTilt P y
  let x := curveAbscissaAtTilt P u
  let A := arcticPhaseScale P u ^ 3
  have hp := ha.trans_le hu.1
  have hy : 0 < y ∧ y < 1 := ⟨(curveAtTilt_ranges P hp).1,
    (curveAtTilt_ranges P hp).2.1.trans (curveAtTilt_ranges P hp).2.2⟩
  have hu' : u ∈ Icc (a / 2) (b + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have ht' := le_min_iff.mp ht
  have hshift : u + t ∈ Icc (a / 2) (b + 1) := by
    have hlo := (abs_le.mp ht'.1).1
    have hhi := (abs_le.mp ht'.2).2
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h3 (w : ℝ) (hw : w ∈ Icc (a / 2) (b + 1)) :
      |iteratedDeriv 3 L w| ≤ MF + Mv + 1 := by
    have hL : L = F + (fun z => y * v z) := by
      funext z
      rw [show L z = F z + v z * y from rfl, Pi.add_apply, mul_comm (v z) y]
    rw [hL, iteratedDeriv_add (hF w hw) (contDiffAt_const.mul (hv w hw)),
      iteratedDeriv_const_mul (hv w hw)]
    refine (abs_add_le _ _).trans ?_
    have hf := hMF (mem_image_of_mem (fun z => |iteratedDeriv 3 F z|) hw)
    have hv' := hMv (mem_image_of_mem (fun z => |iteratedDeriv 3 v z|) hw)
    have hmul : |y * iteratedDeriv 3 v w| ≤ Mv := by
      rw [abs_mul, abs_of_pos hy.1]
      calc
        y * |iteratedDeriv 3 v w| ≤ 1 * Mv := mul_le_mul hy.2.le hv' (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    linarith
  have h0 : L u = x := (curveAbscissaAtTilt_identity P hp).symm
  have h1 : iteratedDeriv 1 L u = 0 := by
    rw [iteratedDeriv_one, (hasDerivAt_tangentAtTilt P y hp).deriv]
    simp [y]
  have h2 : iteratedDeriv 2 L u = 2 * A := iteratedDeriv_tangentAtTilt_two P hp
  have h := abs_taylor_remainder_Icc (f := L) (n := 2) hab' hu' hshift
    (fun w hw => (analyticAt_tangentAtTilt P y (ha'.trans_le hw.1)).contDiffAt) h3
  rw [show u + t - u = t by ring] at h
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_zero, h0, h1, h2] at h
  refine ⟨ha'.trans_le hshift.1, ?_⟩
  change |L (u + t) - x - A * t ^ 2| ≤ _
  convert h using 2
  ring

end

end SixVertexJams.Spectral

namespace SixVertexJams.Probe

open Set Filter Spectral
open scoped Topology

noncomputable section

private theorem abs_sq_sub_sq {t r : ℝ} (hr : 0 ≤ r) :
    |t ^ 2 - r ^ 2| = (|t| + r) * |(|t| - r)| := by
  calc
    _ = |(|t| + r) * (|t| - r)| := by
      congr 1
      rw [← sq_abs t]
      ring
    _ = _ := by rw [abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg _) hr)]

/-- The values of the tilted phase change by fifth order when a true root
is replaced by the corresponding root of the quadratic approximation. -/
private theorem phase_root_replacement {L G : ℝ → ℝ} {A B c r s t : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcA : c ≤ A) (hr : 0 < r)
    (ht : |t| ≤ 2 * r) (hs : |s| = r) (hst : |t - s| = |(|t| - r)|)
    (hroot : L t = A * r ^ 2)
    (hL : ∀ z : ℝ, |z| ≤ 2 * r → |L z - A * z ^ 2| ≤ B * |z| ^ 3)
    (hG : ∀ z : ℝ, |z| ≤ 2 * r → HasDerivAt G (L z - A * r ^ 2) z) :
    |G t - G s| ≤ (32 * B * (8 * B / c)) * r ^ 5 := by
  have hA : 0 < A := hc.trans_le hcA
  have hpow (z : ℝ) (hz : |z| ≤ 2 * r) : B * |z| ^ 3 ≤ 8 * B * r ^ 3 := by
    calc
      _ ≤ B * (2 * r) ^ 3 := by gcongr
      _ = _ := by ring
  have hprod : A * (|t| + r) * |t - s| ≤ 8 * B * r ^ 3 := by
    have h := (hL t ht).trans (hpow t ht)
    rw [hroot, ← mul_sub, abs_mul, abs_of_pos hA, abs_sub_comm (r ^ 2),
      abs_sq_sub_sq hr.le, ← hst] at h
    rwa [mul_assoc]
  have hdist₁ : A * |t - s| ≤ 8 * B * r ^ 2 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      _ = (A * r) * |t - s| := by ring
      _ ≤ A * (|t| + r) * |t - s| := by
        gcongr
        linarith [abs_nonneg t]
      _ ≤ _ := hprod.trans_eq (by ring)
  have hdist₂ : |t - s| ≤ (8 * B / c) * r ^ 2 := by
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hc).2
    calc
      _ = c * |t - s| := by ring
      _ ≤ A * |t - s| := mul_le_mul_of_nonneg_right hcA (abs_nonneg _)
      _ ≤ 8 * B * r ^ 2 := hdist₁
  have hsub : uIcc s t ⊆ Icc (-(2 * r)) (2 * r) :=
    uIcc_subset_Icc (abs_le.mp (hs.trans_le (by linarith))) (abs_le.mp ht)
  have hbound (z : ℝ) (hz : z ∈ uIcc s t) : |z| ≤ 2 * r := abs_le.mpr (hsub hz)
  have hD (z : ℝ) (hz : z ∈ uIcc s t) : ‖L z - A * r ^ 2‖ ≤ 32 * B * r ^ 3 := by
    have hclose : |(|z| - r)| ≤ |t - s| := by
      rw [← hs]
      exact (abs_abs_sub_abs_le_abs_sub z s).trans (abs_sub_left_of_mem_uIcc hz)
    have hprod' : A * |(|z| - r)| ≤ 8 * B * r ^ 2 :=
      (mul_le_mul_of_nonneg_left hclose hA.le).trans hdist₁
    have hsq : A * |z ^ 2 - r ^ 2| ≤ 24 * B * r ^ 3 := by
      rw [abs_sq_sub_sq hr.le]
      calc
        _ = (A * |(|z| - r)|) * (|z| + r) := by ring
        _ ≤ (8 * B * r ^ 2) * (3 * r) := by
          gcongr
          linarith [hbound z hz]
        _ = _ := by ring
    rw [Real.norm_eq_abs, show L z - A * r ^ 2 = (L z - A * z ^ 2) + A * (z ^ 2 - r ^ 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hA]
    linarith [(hL z (hbound z hz)).trans (hpow z (hbound z hz))]
  have hM := (convex_uIcc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hG z (hbound z hz)).hasDerivWithinAt) hD
    (left_mem_uIcc : s ∈ uIcc s t) (right_mem_uIcc : t ∈ uIcc s t)
  simp only [Real.norm_eq_abs] at hM
  calc
    _ ≤ 32 * B * r ^ 3 * |t - s| := hM
    _ ≤ 32 * B * r ^ 3 * ((8 * B / c) * r ^ 2) := by gcongr
    _ = _ := by ring

private theorem edge_leading_term {χ r d : ℝ} (hχ : 0 < χ) (hr : 0 < r)
    (hd : 0 < d) (hDr : d = χ ^ 3 * r ^ 2) :
    4 / 3 * χ ^ 3 * r ^ 3 = 4 * d ^ (3 / 2 : ℝ) / (3 * χ ^ (3 / 2 : ℝ)) := by
  have hA : 0 < χ ^ 3 := pow_pos hχ _
  have hχs : Real.sqrt (χ ^ 3) = χ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hχ.le]
    norm_num
  have hds : Real.sqrt d = Real.sqrt (χ ^ 3) * r := by
    conv_lhs => rw [hDr]
    rw [Real.sqrt_mul hA.le, Real.sqrt_sq hr.le]
  rw [Real.rpow_div_two_eq_sqrt 3 hd.le, Real.rpow_ofNat, ← hχs, hds, mul_pow]
  have hAs : Real.sqrt (χ ^ 3) ^ 3 = χ ^ 3 * Real.sqrt (χ ^ 3) := by
    rw [pow_succ, Real.sq_sqrt hA.le]
  rw [hAs]
  field_simp [(Real.sqrt_pos.2 hA).ne']

set_option maxHeartbeats 300000 in
private theorem tangent_roots_near_radius (P : Parameters) {u d B c r : ℝ}
    (hup : 0 < u) (hc : 0 < c) (hr : 0 < r)
    (hcA : c ≤ arcticPhaseScale P u ^ 3)
    (hDr : d = arcticPhaseScale P u ^ 3 * r ^ 2)
    (hBr : B * (2 * r) ≤ arcticPhaseScale P u ^ 3 / 2)
    (hz : (curveAbscissaAtTilt P u + d, curveHeightAtTilt P u) ∈ largeDeviationDomain P)
    (hloc : ∀ t : ℝ, |t| ≤ 2 * r → 0 < u + t ∧
      |tangentAtTilt P (curveHeightAtTilt P u) (u + t) - curveAbscissaAtTilt P u -
        arcticPhaseScale P u ^ 3 * t ^ 2| ≤ B * |t| ^ 3) :
    let z := (curveAbscissaAtTilt P u + d, curveHeightAtTilt P u)
    |leftTangentTilt P z - u| ≤ 2 * r ∧ |rightTangentTilt P z - u| ≤ 2 * r := by
  let x := curveAbscissaAtTilt P u
  let y := curveHeightAtTilt P u
  let z := (x + d, y)
  let l := leftTangentTilt P z
  let h := rightTangentTilt P z
  let A := arcticPhaseScale P u ^ 3
  let L := fun t : ℝ => tangentAtTilt P y (u + t) - x
  have hA : 0 < A := hc.trans_le hcA
  have hy : y ∈ arcticHeightRange P := hz.1
  change d = A * r ^ 2 at hDr
  change B * (2 * r) ≤ A / 2 at hBr
  change ∀ t : ℝ, |t| ≤ 2 * r → 0 < u + t ∧ |L t - A * t ^ 2| ≤ B * |t| ^ 3 at hloc
  have hbracket (t : ℝ) (ht : |t| = 2 * r) : d < L t := by
    have hE' := (abs_le.mp (hloc t ht.le).2).1
    have hB' : B * (2 * r) ^ 3 ≤ (A / 2) * (2 * r) ^ 2 := by
      calc
        _ = (B * (2 * r)) * (2 * r) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hBr (sq_nonneg _)
    rw [ht, ← sq_abs t, ht] at hE'
    have hAr : 0 < A * r ^ 2 := by positivity
    linarith only [hE', hB', hDr, hAr]
  have hmid : curveTiltAtHeight P y = u := curveTiltAtHeight_curveHeightAtTilt P hup
  have hlpos : 0 < l := (leftTangentTilt_spec P hz).1.1
  have hlu : l < u := (leftTangentTilt_spec P hz).1.2.trans_eq hmid
  have hul : u < h := hmid.symm.trans_lt (rightTangentTilt_spec P hz).1
  have hleq : tangentAtTilt P y l = x + d := (leftTangentTilt_spec P hz).2
  have hheq : tangentAtTilt P y h = x + d := (rightTangentTilt_spec P hz).2
  have habsneg : |-(2 * r)| = 2 * r := by simp [abs_of_nonneg hr.le]
  have habspos : |2 * r| = 2 * r := abs_of_nonneg (by positivity)
  have hlnear : u - 2 * r < l := by
    by_contra! hbad
    have h₁ := (hloc _ habsneg.le).1
    rw [← sub_eq_add_neg] at h₁
    have h₂ := (tangentAtTilt_strictAntiOn_left P hy).antitoneOn
      (show l ∈ Ioc 0 (curveTiltAtHeight P y) from ⟨hlpos, hlu.le.trans_eq hmid.symm⟩)
      (show u - 2 * r ∈ Ioc 0 (curveTiltAtHeight P y) from ⟨h₁, by rw [hmid]; linarith only [hr]⟩) hbad
    have h₃ := hbracket _ habsneg
    change d < tangentAtTilt P y (u + -(2 * r)) - x at h₃
    rw [← sub_eq_add_neg] at h₃
    linarith only [h₂, h₃, hleq]
  have hhnear : h < u + 2 * r := by
    by_contra! hbad
    have h₂ := (tangentAtTilt_strictMonoOn_right P hy).monotoneOn
      (show u + 2 * r ∈ Ici (curveTiltAtHeight P y) from by rw [hmid]; change u ≤ _; linarith only [hr])
      (show h ∈ Ici (curveTiltAtHeight P y) from hmid.trans_le hul.le) hbad
    have h₃ := hbracket _ habspos
    change d < tangentAtTilt P y (u + 2 * r) - x at h₃
    linarith only [h₂, h₃, hheq]
  let tm := l - u
  let tp := h - u
  have htm : |tm| ≤ 2 * r := abs_le.mpr ⟨by dsimp [tm]; linarith only [hlnear], by dsimp [tm]; linarith only [hlu, hr]⟩
  have htp : |tp| ≤ 2 * r := abs_le.mpr ⟨by dsimp [tp]; linarith only [hul, hr], by dsimp [tp]; linarith only [hhnear]⟩
  exact ⟨htm, htp⟩

private theorem phase_drop_from_nearby_roots {L G : ℝ → ℝ} {A B M c r tm tp : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcA : c ≤ A) (hr : 0 < r)
    (htm : |tm| ≤ 2 * r) (htp : |tp| ≤ 2 * r) (htm₀ : tm < 0) (htp₀ : 0 < tp)
    (htrm : L tm = A * r ^ 2) (htrp : L tp = A * r ^ 2)
    (hL : ∀ z : ℝ, |z| ≤ 2 * r → |L z - A * z ^ 2| ≤ B * |z| ^ 3)
    (hG : ∀ z : ℝ, |z| ≤ 2 * r → HasDerivAt G (L z - A * r ^ 2) z)
    (hsym : |G (-r) - G r - 4 / 3 * A * r ^ 3| ≤ M * r ^ 5) :
    |G tm - G tp - 4 / 3 * A * r ^ 3| ≤ (2 * (32 * B * (8 * B / c)) + M) * r ^ 5 := by
  let E := 32 * B * (8 * B / c)
  have hsigm : |tm - (-r)| = |(|tm| - r)| := by
    rw [abs_of_neg htm₀, ← abs_neg (tm - -r)]
    congr 1
    ring
  have hsigp : |tp - r| = |(|tp| - r)| := by rw [abs_of_pos htp₀]
  have hem : |G tm - G (-r)| ≤ E * r ^ 5 :=
    phase_root_replacement hB hc hcA hr htm (by simp [abs_of_pos hr]) hsigm htrm
      hL hG
  have hep : |G tp - G r| ≤ E * r ^ 5 :=
    phase_root_replacement hB hc hcA hr htp (abs_of_pos hr) hsigp htrp
      hL hG
  have herror : |G tm - G tp - 4 / 3 * A * r ^ 3| ≤ (2 * E + M) * r ^ 5 := by
    have heq : G tm - G tp - 4 / 3 * A * r ^ 3 =
        ((G tm - G (-r)) - (G tp - G r)) + (G (-r) - G r - 4 / 3 * A * r ^ 3) := by ring
    rw [heq]
    calc
      _ ≤ |(G tm - G (-r)) - (G tp - G r)| + |G (-r) - G r - 4 / 3 * A * r ^ 3| := abs_add_le _ _
      _ ≤ (|G tm - G (-r)| + |G tp - G r|) + |G (-r) - G r - 4 / 3 * A * r ^ 3| :=
        add_le_add_right (abs_sub _ _) _
      _ ≤ (E * r ^ 5 + E * r ^ 5) + M * r ^ 5 := add_le_add (add_le_add hem hep) hsym
      _ = _ := by ring
  exact herror

private theorem hasDerivAt_shift_sub_linear {F : ℝ → ℝ} {u t d m : ℝ}
    (hF : HasDerivAt F m (u + t)) :
    HasDerivAt (fun w => F (u + w) - d * w) (m - d) t := by
  have hs : HasDerivAt (fun v : ℝ => u + v) 1 t := (hasDerivAt_id' t).const_add u
  have hc := hF.comp t hs
  rw [mul_one] at hc
  have hd : HasDerivAt (fun v : ℝ => d * v) d t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul d
  exact hc.fun_sub hd

private theorem hasDerivAt_edge_arcticPhase (P : Parameters) (u : ℝ) {w : ℝ}
    (hw : 0 < w) :
    HasDerivAt (arcticPhase P u)
      (tangentAtTilt P (curveHeightAtTilt P u) w - curveAbscissaAtTilt P u) w := by
  let x := curveAbscissaAtTilt P u
  let y := curveHeightAtTilt P u
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hF := hasDerivAt_arcticBoundaryFreeEnergy P hw
  have hX : HasDerivAt (fun v : ℝ => x * v) x w := by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul x
  have hY : HasDerivAt (fun v : ℝ => y * rowEnergy q v) (y * (-rowSlope q w)) w :=
    (hasDerivAt_rowEnergy hq hw).const_mul y
  unfold arcticPhase phase tangentAtTilt tangentLine
  change HasDerivAt (fun v => arcticBoundaryFreeEnergy P v - x * v - y * rowEnergy q v)
    (secantMeanAtTilt P w + rowSlope q w * y - x) w
  apply ((hF.fun_sub hX).fun_sub hY).congr_deriv
  ring

private theorem hasDerivAt_shifted_arcticPhase (P : Parameters) (u d : ℝ) {t : ℝ}
    (hpos : 0 < u + t) :
    HasDerivAt (fun v => arcticPhase P u (u + v) - d * v)
      (tangentAtTilt P (curveHeightAtTilt P u) (u + t) - curveAbscissaAtTilt P u - d) t :=
  hasDerivAt_shift_sub_linear (hasDerivAt_edge_arcticPhase P u hpos)

set_option maxHeartbeats 300000 in
private theorem phase_drop_at_radius (P : Parameters) {u d B M c r : ℝ}
    (hup : 0 < u) (hB : 0 < B) (hc : 0 < c) (hr : 0 < r)
    (hcA : c ≤ arcticPhaseScale P u ^ 3)
    (hDr : d = arcticPhaseScale P u ^ 3 * r ^ 2)
    (hBr : B * (2 * r) ≤ arcticPhaseScale P u ^ 3 / 2)
    (hz : (curveAbscissaAtTilt P u + d, curveHeightAtTilt P u) ∈ largeDeviationDomain P)
    (hloc : ∀ t : ℝ, |t| ≤ 2 * r → 0 < u + t ∧
      |tangentAtTilt P (curveHeightAtTilt P u) (u + t) - curveAbscissaAtTilt P u -
        arcticPhaseScale P u ^ 3 * t ^ 2| ≤ B * |t| ^ 3)
    (hsym : |arcticPhase P u (u + r) - arcticPhase P u (u - r) -
      2 * arcticPhaseScale P u ^ 3 * r ^ 3 / 3| ≤ M * r ^ 5) :
    let z := (curveAbscissaAtTilt P u + d, curveHeightAtTilt P u)
    let l := leftTangentTilt P z
    let h := rightTangentTilt P z
    |d * (h - l) - (arcticPhase P u h - arcticPhase P u l) -
      4 / 3 * arcticPhaseScale P u ^ 3 * r ^ 3| ≤ (2 * (32 * B * (8 * B / c)) + M) * r ^ 5 := by
  let x := curveAbscissaAtTilt P u
  let y := curveHeightAtTilt P u
  let z := (x + d, y)
  let l := leftTangentTilt P z
  let h := rightTangentTilt P z
  let A := arcticPhaseScale P u ^ 3
  let L := fun t : ℝ => tangentAtTilt P y (u + t) - x
  let E := 32 * B * (8 * B / c)
  change d = A * r ^ 2 at hDr
  change B * (2 * r) ≤ A / 2 at hBr
  change ∀ t : ℝ, |t| ≤ 2 * r → 0 < u + t ∧ |L t - A * t ^ 2| ≤ B * |t| ^ 3 at hloc
  change |arcticPhase P u (u + r) - arcticPhase P u (u - r) - 2 * A * r ^ 3 / 3| ≤ M * r ^ 5 at hsym
  obtain ⟨htm, htp⟩ := tangent_roots_near_radius P hup hc hr hcA hDr hBr hz hloc
  let tm := l - u
  let tp := h - u
  have hmid : curveTiltAtHeight P y = u := curveTiltAtHeight_curveHeightAtTilt P hup
  have hlu : l < u := (leftTangentTilt_spec P hz).1.2.trans_eq hmid
  have hul : u < h := hmid.symm.trans_lt (rightTangentTilt_spec P hz).1
  have hleq : tangentAtTilt P y l = x + d := (leftTangentTilt_spec P hz).2
  have hheq : tangentAtTilt P y h = x + d := (rightTangentTilt_spec P hz).2
  have htm₀ : tm < 0 := sub_neg.mpr hlu
  have htp₀ : 0 < tp := sub_pos.mpr hul
  have htrm : L tm = A * r ^ 2 := by
    dsimp only [L, tm]
    rw [show u + (l - u) = l by ring, hleq, ← hDr]
    ring
  have htrp : L tp = A * r ^ 2 := by
    dsimp only [L, tp]
    rw [show u + (h - u) = h by ring, hheq, ← hDr]
    ring
  let G := fun t : ℝ => arcticPhase P u (u + t) - d * t
  have hG (t : ℝ) (ht : |t| ≤ 2 * r) : HasDerivAt G (L t - A * r ^ 2) t := by
    have hp := hasDerivAt_shifted_arcticPhase P u d (hloc t ht).1
    exact hp.congr_deriv (congrArg (fun z => L t - z) hDr)
  have hsym' : |G (-r) - G r - 4 / 3 * A * r ^ 3| ≤ M * r ^ 5 := by
    have heq : G (-r) - G r - 4 / 3 * A * r ^ 3 =
        -(arcticPhase P u (u + r) - arcticPhase P u (u - r) - 2 * A * r ^ 3 / 3) := by
      dsimp only [G]
      rw [← sub_eq_add_neg, hDr]
      ring
    rw [heq, abs_neg]
    exact hsym
  have herror := phase_drop_from_nearby_roots hB hc hcA hr htm htp htm₀ htp₀ htrm htrp
    (fun t ht => (hloc t ht).2) hG hsym'
  have hrate : G tm - G tp = d * (h - l) - (arcticPhase P u h - arcticPhase P u l) := by
    dsimp only [G, tm, tp]
    rw [show u + (l - u) = l by ring, show u + (h - u) = h by ring]
    ring
  change |d * (h - l) - (arcticPhase P u h - arcticPhase P u l) - 4 / 3 * A * r ^ 3| ≤ _
  rwa [← hrate]

set_option maxHeartbeats 300000 in
/-- The phase drop between the two tangent roots has the expansion (4.16).
The quoted error uses a fixed constant over the compact interval of tilts. -/
theorem arcticPhase_drop_edge_uniform (P : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ u ∈ Icc a b, ∀ d : ℝ, 0 < d → d ≤ δ →
        let z := (curveAbscissaAtTilt P u + d, curveHeightAtTilt P u)
        let l := leftTangentTilt P z
        let h := rightTangentTilt P z
        z ∈ largeDeviationDomain P ∧
          |d * (h - l) - (arcticPhase P u h - arcticPhase P u l) -
              4 * d ^ (3 / 2 : ℝ) / (3 * arcticPhaseScale P u ^ (3 / 2 : ℝ))| ≤
            C * d ^ (5 / 2 : ℝ) := by
  obtain ⟨B, δL, hB, hδL, hL⟩ := tangentAtTilt_uniform_quadratic P ha hab
  obtain ⟨M, δΦ, hM, hδΦ, hΦ⟩ := arcticPhase_uniform_expansion P ha hab
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  have hχ (u : ℝ) (hu : u ∈ Icc a b) : 0 < arcticPhaseScale P u :=
    arcticPhaseScale_pos P (ha.trans_le hu.1)
  have hχc : ContinuousOn (arcticPhaseScale P) (Icc a b) :=
    fun u hu => (continuousAt_arcticPhaseScale P (ha.trans_le hu.1)).continuousWithinAt
  have hXc : ContinuousOn (curveAbscissaAtTilt P) (Icc a b) :=
    fun u hu => (analyticAt_curveAbscissaAtTilt P (ha.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀, hcmin⟩ := isCompact_Icc.exists_isMinOn hne hχc
  obtain ⟨u₁, hu₁, hXmax⟩ := isCompact_Icc.exists_isMaxOn hne hXc
  let c := arcticPhaseScale P u₀ ^ 3
  let x₀ := curveAbscissaAtTilt P u₁
  have hc : 0 < c := pow_pos (hχ u₀ hu₀) _
  have hX : x₀ < 1 := (curveAtTilt_ranges P (ha.trans_le hu₁.1)).2.2
  let ρ := min (min (δL / 2) δΦ) (c / (4 * B))
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) hδΦ) (by positivity)
  let δ := min ((1 - x₀) / 2) (c * ρ ^ 2)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  let E := 32 * B * (8 * B / c)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨(2 * E + M) / (Real.sqrt c) ^ 5, δ, by positivity, hδ, ?_⟩
  intro u hu d hd hdδ
  let x := curveAbscissaAtTilt P u
  let y := curveHeightAtTilt P u
  let χ := arcticPhaseScale P u
  let A := χ ^ 3
  let z := (x + d, y)
  have hup := ha.trans_le hu.1
  have hy : y ∈ arcticHeightRange P := curveHeightAtTilt_mem_range P hup
  have hz : z ∈ largeDeviationDomain P := by
    refine ⟨hy, ?_, ?_⟩
    · change arcticGraph P y < x + d
      rw [show arcticGraph P y = x from arcticGraph_curveHeightAtTilt P hup]
      linarith
    · have hx₁ : x ≤ x₀ := hXmax hu
      have hd' := (le_min_iff.mp hdδ).1
      change x + d < 1
      linarith
  let l := leftTangentTilt P z
  let h := rightTangentTilt P z
  let r := Real.sqrt (d / A)
  have hcA : c ≤ A := pow_le_pow_left₀ (hχ u₀ hu₀).le (hcmin hu) 3
  have hA := hc.trans_le hcA
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hd hA)
  have hDr : d = A * r ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt (div_nonneg hd.le hA.le), mul_div_cancel₀ _ hA.ne']
  have hrρ : r ≤ ρ := by
    apply (Real.sqrt_le_left hρ.le).2
    apply (div_le_iff₀ hA).2
    exact (le_min_iff.mp hdδ).2.trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcA (sq_nonneg ρ))
  have hrL : 2 * r ≤ δL := by
    have hρL := hrρ.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hrΦ : r ≤ δΦ := hrρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  let L := fun t : ℝ => tangentAtTilt P y (u + t) - x
  have hloc (t : ℝ) (ht : |t| ≤ 2 * r) :
      0 < u + t ∧ |L t - A * t ^ 2| ≤ B * |t| ^ 3 := hL u hu t (ht.trans hrL)
  have hBr : B * (2 * r) ≤ A / 2 := by
    have h₀ : r ≤ c / (4 * B) := hrρ.trans (min_le_right _ _)
    have h₁ : (4 * B) * r ≤ c := by simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 4 * B)).1 h₀
    linarith

  have hsym := (hΦ u hu r (by simpa only [abs_of_pos hr] using hrΦ)).2
  rw [abs_of_pos hr] at hsym
  have herror := phase_drop_at_radius P hup hB hc hr hcA hDr hBr hz hloc hsym
  have hleading : 4 / 3 * A * r ^ 3 = 4 * d ^ (3 / 2 : ℝ) / (3 * χ ^ (3 / 2 : ℝ)) :=
    edge_leading_term (hχ u hu) hr hd hDr
  have hden : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hr' : r ≤ Real.sqrt d / Real.sqrt c := by
    dsimp only [r]
    rw [Real.sqrt_div hd.le]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg d) hden (Real.sqrt_le_sqrt hcA)
  refine ⟨hz, ?_⟩
  change |d * (h - l) - (arcticPhase P u h - arcticPhase P u l) -
      4 * d ^ (3 / 2 : ℝ) / (3 * χ ^ (3 / 2 : ℝ))| ≤ _
  rw [← hleading]
  calc
    _ ≤ (2 * E + M) * r ^ 5 := herror
    _ ≤ (2 * E + M) * (Real.sqrt d / Real.sqrt c) ^ 5 := by gcongr
    _ = _ := by
      rw [Real.rpow_div_two_eq_sqrt 5 hd.le, Real.rpow_ofNat, div_pow]
      ring

theorem arcticRate_eq_phase_drop_at_edge (P : Parameters) (u d : ℝ) :
    let z := (curveAbscissaAtTilt P u + d, curveHeightAtTilt P u)
    let l := leftTangentTilt P z
    let h := rightTangentTilt P z
    arcticRate P z = d * (h - l) - (arcticPhase P u h - arcticPhase P u l) := by
  dsimp only
  rw [arcticRate_eq_phase_sub]
  simp only [arcticPhase, phase, arcticBoundaryFreeEnergy, boundaryFreeEnergyForRegime]
  ring

/-- Proposition 4.5, with its exact uniform error rate over compact intervals. -/
theorem arcticRate_edge_uniform (P : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ u ∈ Icc a b, ∀ d : ℝ, 0 < d → d ≤ δ →
        let z := (curveAbscissaAtTilt P u + d, curveHeightAtTilt P u)
        z ∈ largeDeviationDomain P ∧
          |arcticRate P z - 4 * d ^ (3 / 2 : ℝ) / (3 * arcticPhaseScale P u ^ (3 / 2 : ℝ))| ≤
            C * d ^ (5 / 2 : ℝ) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := arcticPhase_drop_edge_uniform P ha hab
  refine ⟨C, δ, hC, hδ, fun u hu d hd hdδ => ?_⟩
  dsimp only
  rw [arcticRate_eq_phase_drop_at_edge]
  exact h u hu d hd hdδ

end

end SixVertexJams.Probe
