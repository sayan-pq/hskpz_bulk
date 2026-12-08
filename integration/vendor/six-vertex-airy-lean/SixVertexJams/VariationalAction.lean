import SixVertexJams.TangentAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Variational comparison for tangent paths

On each interval the free path action is bounded below by its supporting
affine function at the corresponding tangent speed. Equality forces the
speed to be constant almost everywhere.
-/

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

theorem continuousOn_freePathAction (W : Weights) :
    ContinuousOn (freePathAction W) (Ici 0) := by
  intro w hw
  have hw' : 0 ≤ w := hw
  rcases eq_or_lt_of_le hw' with rfl | hp
  · rw [ContinuousWithinAt, freePathAction_zero]
    exact continuousAt_freePathAction_zero_right W
  · exact (hasDerivAt_freePathAction W hp).continuousAt.continuousWithinAt

theorem intervalIntegrable_freePathAction (W : Weights) {a b : ℝ} {v : ℝ → ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hvn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] v) :
    IntervalIntegrable (fun t => freePathAction W (v t)) volume a b := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hV : Integrable v μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hv
  have hU : Integrable (fun t => v t + rowFreeEnergy W 1) μ := hV.add (integrable_const _)
  have hC : Continuous (fun w => freePathAction W (max w 0)) :=
    (continuousOn_freePathAction W).comp_continuous (continuous_id.max continuous_const)
      (fun t => mem_Ici.mpr (le_max_right t 0))
  have hM : AEStronglyMeasurable (fun t => freePathAction W (v t)) μ := by
    apply (hC.measurable.comp_aemeasurable hV.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [hvn] with t ht
    exact congrArg (freePathAction W) (max_eq_left ht)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  apply hU.mono' hM
  filter_upwards [hvn] with t ht
  rw [Real.norm_eq_abs, abs_of_nonpos (freePathAction_nonpos W ht)]
  have h := freePathSupport_le_action W (u := 1) (by norm_num) ht
  simp only [freePathSupport, neg_mul, one_mul] at h
  linarith

private def freePathGap (W : Weights) (u w : ℝ) : ℝ :=
  freePathAction W w - freePathSupport W u w

/-- The integrated supporting inequality on one segment, including its
almost-everywhere equality characterization. -/
theorem freePathAction_integrated_support (W : Weights) {a b u : ℝ} {v : ℝ → ℝ}
    (hab : a ≤ b) (hu : 0 < u) (hv : IntervalIntegrable v volume a b)
    (hvn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] v) :
    let L := freePathAction W
    let s := stepMean W u
    let Q := (b - a) * L s - u * ((∫ t in a..b, v t) - (b - a) * s)
    Q ≤ (∫ t in a..b, L (v t)) ∧
      (Q = (∫ t in a..b, L (v t)) →
        v =ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] (fun _ => s)) := by
  let L := freePathAction W
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let G := fun t => freePathGap W u (v t)
  let Q := (b - a) * L (stepMean W u) - u * ((∫ t in a..b, v t) - (b - a) * stepMean W u)
  have hL := intervalIntegrable_freePathAction W hab hv hvn
  have hS : IntervalIntegrable (fun t => freePathSupport W u (v t)) volume a b :=
    (hv.const_mul (-u)).sub (intervalIntegrable_const (c := rowFreeEnergy W u))
  have hG : IntervalIntegrable G volume a b := hL.sub hS
  have hGint : Integrable G μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hG
  have hG₀ : 0 ≤ᵐ[μ] G := by
    filter_upwards [hvn] with t ht
    exact sub_nonneg.mpr (freePathSupport_le_action W hu ht)
  have hQ : ∫ t in a..b, freePathSupport W u (v t) = Q := by
    rw [show (fun t => freePathSupport W u (v t)) =
      (fun t => -u * v t - rowFreeEnergy W u) from rfl]
    rw [intervalIntegral.integral_sub (hv.const_mul (-u)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    dsimp [Q, L]
    rw [freePathAction_at_mean W hu]
    simp only [freePathSupport]
    ring
  have hdiff : (∫ t, G t ∂μ) = (∫ t in a..b, L (v t)) - Q := by
    rw [← intervalIntegral.integral_of_le hab]
    change (∫ t in a..b, L (v t) - freePathSupport W u (v t)) = _
    rw [intervalIntegral.integral_sub hL hS, hQ]
  have hnn := integral_nonneg_of_ae hG₀
  rw [hdiff] at hnn
  refine ⟨sub_nonneg.mp hnn, ?_⟩
  intro heq
  change Q = (∫ t in a..b, L (v t)) at heq
  have hz : (∫ t, G t ∂μ) = 0 := by rw [hdiff, heq, sub_self]
  have hGz := (integral_eq_zero_iff_of_nonneg_ae hG₀ hGint).mp hz
  filter_upwards [hGz, hvn] with t ht hv₀
  by_contra! hne
  have hs := freePathAction_strict_support W hu hv₀ hne
  exact (sub_pos.mpr hs).ne' ht

end

end SixVertexJams

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Spectral
open scoped Topology Interval

noncomputable section

/-- The joined tangent path (4.14), with height as its argument. -/
def joinedTangentPath (P : Parameters) (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  if t ≤ z.2 then z.1 + stepMean P.weights (leftTangentTilt P z) * (t - z.2)
  else z.1 + stepMean P.weights (rightTangentTilt P z) * (t - z.2)

private theorem interval_eq_const_of_ae {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (he : f =ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] (fun _ => c)) :
    (∫ t in a..b, f t) = (b - a) * c := by
  have he' : f =ᵐ[(volume : Measure ℝ).restrict (uIoc a b)] (fun _ => c) := by
    simpa only [uIoc_of_le hab] using he
  calc
    _ = ∫ t in a..b, c := intervalIntegral.integral_congr_ae_restrict he'
    _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]


/-- The tangent action is minimal among paths represented by their
integrable nonnegative speeds. Equality identifies the entire path. -/
theorem joinedTangentPath_minimal_action (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) (f w : ℝ → ℝ) :
    let l := leftTangentTilt P z
    let h := rightTangentTilt P z
    let a := curveHeightAtTilt P l
    let b := curveHeightAtTilt P h
    let A := (z.2 - a) * freePathAction P.weights (stepMean P.weights l) +
      (b - z.2) * freePathAction P.weights (stepMean P.weights h)
    IntervalIntegrable w volume a b →
    (0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] w) →
    (∀ t ∈ Icc a b, f t = curveAbscissaAtTilt P l + ∫ s in a..t, w s) →
    f b = curveAbscissaAtTilt P h →
    z.1 ≤ f z.2 →
    A ≤ (∫ t in a..b, freePathAction P.weights (w t)) ∧
      (A = (∫ t in a..b, freePathAction P.weights (w t)) →
        EqOn f (joinedTangentPath P z) (Icc a b)) := by
  let l := leftTangentTilt P z
  let h := rightTangentTilt P z
  let a := curveHeightAtTilt P l
  let b := curveHeightAtTilt P h
  let xL := curveAbscissaAtTilt P l
  let xR := curveAbscissaAtTilt P h
  let y := z.2
  let x := z.1
  let vL := stepMean P.weights l
  let vR := stepMean P.weights h
  let L := freePathAction P.weights
  let k := curveTiltAtHeight P y
  have hl : 0 < l := (leftTangentTilt_spec P hz).1.1
  have hlk : l < k := (leftTangentTilt_spec P hz).1.2
  have hkh : k < h := (rightTangentTilt_spec P hz).1
  have hlh := hlk.trans hkh
  have hk : 0 < k := hl.trans hlk
  have hh : 0 < h := hl.trans hlh
  have hyk : curveHeightAtTilt P k = y := curveHeightAtTilt_curveTiltAtHeight P hz.1
  have hay : a < y := ((curveHeightAtTilt_strictMonoOn P) hl hk hlk).trans_eq hyk
  have hyb : y < b := hyk.symm.trans_lt ((curveHeightAtTilt_strictMonoOn P) hk hh hkh)
  have hab := hay.trans hyb
  dsimp only
  intro hw hwn hf hEnd hObs
  change IntervalIntegrable w volume a b at hw
  change 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] w at hwn
  change ∀ t ∈ Icc a b, f t = xL + ∫ s in a..t, w s at hf
  change f b = xR at hEnd
  change x ≤ f y at hObs
  have hXl : xL = secantMeanAtTilt P l + vL * a := curveAbscissaAtTilt_identity P hl
  have hXr : xR = secantMeanAtTilt P h + vR * b := curveAbscissaAtTilt_identity P hh
  have htl : secantMeanAtTilt P l + vL * y = x := (leftTangentTilt_spec P hz).2
  have htr : secantMeanAtTilt P h + vR * y = x := (rightTangentTilt_spec P hz).2
  have hdL : x - xL = (y - a) * vL := by linear_combination -htl - hXl
  have hdR : xR - x = (b - y) * vR := by linear_combination hXr + htr
  have hSubL : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hyb.le
  have hSubR : Icc y b ⊆ Icc a b := Icc_subset_Icc_left hay.le
  have hwL : IntervalIntegrable w volume a y := hw.mono_set (by simpa only [uIcc_of_le hab.le, uIcc_of_le hay.le] using hSubL)
  have hwR : IntervalIntegrable w volume y b := hw.mono_set (by simpa only [uIcc_of_le hab.le, uIcc_of_le hyb.le] using hSubR)
  have hnL := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc_right hyb.le)) hwn
  have hnR := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc_left hay.le)) hwn
  have hsL := freePathAction_integrated_support P.weights hay.le hl hwL hnL
  have hsR := freePathAction_integrated_support P.weights hyb.le hh hwR hnR
  have hfY := hf y ⟨hay.le, hyb.le⟩
  have hfEnd := hf b (right_mem_Icc.mpr hab.le)
  rw [hEnd] at hfEnd
  have hmass := intervalIntegral.integral_add_adjacent_intervals hwL hwR
  have hmassL : (∫ t in a..y, w t) - (y - a) * vL = f y - x := by
    linarith only [hfY, hdL]
  have hmassR : (∫ t in y..b, w t) - (b - y) * vR = x - f y := by
    linarith only [hfY, hfEnd, hdR, hmass]
  let AL := (y - a) * L vL
  let AR := (b - y) * L vR
  let SL := ∫ t in a..y, L (w t)
  let SR := ∫ t in y..b, L (w t)
  let QL := (y - a) * L vL - l * ((∫ t in a..y, w t) - (y - a) * vL)
  let QR := (b - y) * L vR - h * ((∫ t in y..b, w t) - (b - y) * vR)
  change QL ≤ SL ∧ (QL = SL → w =ᵐ[(volume : Measure ℝ).restrict (Ioc a y)] fun _ => vL) at hsL
  change QR ≤ SR ∧ (QR = SR → w =ᵐ[(volume : Measure ℝ).restrict (Ioc y b)] fun _ => vR) at hsR
  have hQ : QL + QR = AL + AR + (h - l) * (f y - x) := by
    dsimp only [QL, QR, AL, AR]
    rw [hmassL, hmassR]
    ring
  have hcost : SL + SR = (∫ t in a..b, L (w t)) := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_freePathAction P.weights hay.le hwL hnL)
    (intervalIntegrable_freePathAction P.weights hyb.le hwR hnR)
  have h₀ : 0 ≤ (h - l) * (f y - x) := mul_nonneg (sub_nonneg.mpr hlh.le) (sub_nonneg.mpr hObs)
  change AL + AR ≤ (∫ t in a..b, L (w t)) ∧
    (AL + AR = (∫ t in a..b, L (w t)) → EqOn f (joinedTangentPath P z) (Icc a b))
  rw [← hcost]
  refine ⟨by linarith only [hQ, h₀, hsL.1, hsR.1], ?_⟩
  intro hEq
  have hela : QL = SL := by linarith only [hQ, h₀, hsL.1, hsR.1, hEq]
  have hera : QR = SR := by linarith only [hQ, h₀, hsL.1, hsR.1, hEq]
  have aeL := hsL.2 hela
  have aeR := hsR.2 hera
  intro t ht
  by_cases hty : t ≤ y
  · have haet := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc_right hty)) aeL
    have hi := interval_eq_const_of_ae ht.1 haet
    rw [hf t ht, hi, joinedTangentPath, if_pos (show t ≤ z.2 from hty)]
    change xL + (t - a) * vL = x + vL * (t - y)
    linear_combination -hdL
  · have hyt := le_of_not_ge hty
    have haet := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc_right ht.2)) aeR
    have hi := interval_eq_const_of_ae hyt haet
    have hwT : IntervalIntegrable w volume y t := hwR.mono_set (by
      simpa only [uIcc_of_le hyb.le, uIcc_of_le hyt] using (Icc_subset_Icc_right ht.2 : Icc y t ⊆ Icc y b))
    have hParts := intervalIntegral.integral_add_adjacent_intervals hwL hwT
    rw [hf t ht, ← hParts, hi, interval_eq_const_of_ae hay.le aeL,
      joinedTangentPath, if_neg (show ¬t ≤ z.2 from hty)]
    change xL + ((y - a) * vL + (t - y) * vR) = x + vR * (t - y)
    linear_combination -hdL


/-- A speed representative of the joined path. -/
def joinedTangentSpeed (P : Parameters) (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  if t ≤ z.2 then stepMean P.weights (leftTangentTilt P z)
  else stepMean P.weights (rightTangentTilt P z)

/-- The joined path realizes the endpoints, constraint and action in the
variational comparison. -/
theorem joinedTangentPath_admissible (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) :
    let l := leftTangentTilt P z
    let h := rightTangentTilt P z
    let a := curveHeightAtTilt P l
    let b := curveHeightAtTilt P h
    let w := joinedTangentSpeed P z
    let f := joinedTangentPath P z
    IntervalIntegrable w volume a b ∧
    (0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] w) ∧
    (∀ t ∈ Icc a b, f t = curveAbscissaAtTilt P l + ∫ s in a..t, w s) ∧
    f b = curveAbscissaAtTilt P h ∧ f z.2 = z.1 ∧
    (∫ t in a..b, freePathAction P.weights (w t)) =
      (z.2 - a) * freePathAction P.weights (stepMean P.weights l) +
      (b - z.2) * freePathAction P.weights (stepMean P.weights h) := by
  let l := leftTangentTilt P z
  let h := rightTangentTilt P z
  let a := curveHeightAtTilt P l
  let b := curveHeightAtTilt P h
  let xL := curveAbscissaAtTilt P l
  let xR := curveAbscissaAtTilt P h
  let y := z.2
  let x := z.1
  let vL := stepMean P.weights l
  let vR := stepMean P.weights h
  let w := joinedTangentSpeed P z
  let f := joinedTangentPath P z
  let L := freePathAction P.weights
  let k := curveTiltAtHeight P y
  have hl : 0 < l := (leftTangentTilt_spec P hz).1.1
  have hlk : l < k := (leftTangentTilt_spec P hz).1.2
  have hkh : k < h := (rightTangentTilt_spec P hz).1
  have hk : 0 < k := hl.trans hlk
  have hh : 0 < h := hk.trans hkh
  have hyk : curveHeightAtTilt P k = y := curveHeightAtTilt_curveTiltAtHeight P hz.1
  have hay : a < y := ((curveHeightAtTilt_strictMonoOn P) hl hk hlk).trans_eq hyk
  have hyb : y < b := hyk.symm.trans_lt ((curveHeightAtTilt_strictMonoOn P) hk hh hkh)
  have hXl : xL = secantMeanAtTilt P l + vL * a := curveAbscissaAtTilt_identity P hl
  have hXr : xR = secantMeanAtTilt P h + vR * b := curveAbscissaAtTilt_identity P hh
  have htl : secantMeanAtTilt P l + vL * y = x := (leftTangentTilt_spec P hz).2
  have htr : secantMeanAtTilt P h + vR * y = x := (rightTangentTilt_spec P hz).2
  have hdL : x - xL = (y - a) * vL := by linear_combination -htl - hXl
  have hdR : xR - x = (b - y) * vR := by linear_combination hXr + htr
  have hvl : 0 < vL := by
    change 0 < stepMean P.weights l
    rw [stepMean_eq_rowSlope]
    exact rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _) hl
  have hvr : 0 < vR := by
    change 0 < stepMean P.weights h
    rw [stepMean_eq_rowSlope]
    exact rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _) hh
  have hwn (t : ℝ) : 0 ≤ w t := by
    unfold w joinedTangentSpeed
    split_ifs
    · exact hvl.le
    · exact hvr.le
  have heL : w =ᵐ[(volume : Measure ℝ).restrict (Ioc a y)] (fun _ => vL) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact if_pos ht.2
  have heR : w =ᵐ[(volume : Measure ℝ).restrict (Ioc y b)] (fun _ => vR) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact if_neg ht.1.not_ge
  have hwL : IntervalIntegrable w volume a y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hay.le).2
      ((integrable_congr heL).2 (integrable_const _))
  have hwR : IntervalIntegrable w volume y b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hyb.le).2
      ((integrable_congr heR).2 (integrable_const _))
  have hP (t : ℝ) (ht : t ∈ Icc a b) : f t = xL + (∫ s in a..t, w s) := by
    by_cases hty : t ≤ y
    · have htAE := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc_right hty)) heL
      rw [interval_eq_const_of_ae ht.1 htAE]
      change (if t ≤ y then x + vL * (t - y) else x + vR * (t - y)) = _
      rw [if_pos hty]
      linear_combination hdL
    · have hyt := le_of_not_ge hty
      have htAE := ae_mono (Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc_right ht.2)) heR
      have htW : IntervalIntegrable w volume y t := hwR.mono_set (by
        simpa only [uIcc_of_le hyb.le, uIcc_of_le hyt] using (Icc_subset_Icc_right ht.2 : Icc y t ⊆ Icc y b))
      rw [← intervalIntegral.integral_add_adjacent_intervals hwL htW, interval_eq_const_of_ae hay.le heL,
        interval_eq_const_of_ae hyt htAE]
      change (if t ≤ y then x + vL * (t - y) else x + vR * (t - y)) = _
      rw [if_neg hty]
      linear_combination hdL
  have hR : f b = xR := by
    change (if b ≤ y then x + vL * (b - y) else x + vR * (b - y)) = xR
    rw [if_neg hyb.not_ge]
    linear_combination -hdR
  have hy₀ : f y = x := by
    change (if y ≤ y then x + vL * (y - y) else x + vR * (y - y)) = x
    simp
  have hCostL := intervalIntegrable_freePathAction P.weights hay.le hwL (Eventually.of_forall hwn)
  have hCostR := intervalIntegrable_freePathAction P.weights hyb.le hwR (Eventually.of_forall hwn)
  refine ⟨hwL.trans hwR, Eventually.of_forall hwn, hP, hR, hy₀, ?_⟩
  change (∫ t in a..b, L (w t)) = (y - a) * L vL + (b - y) * L vR
  rw [← intervalIntegral.integral_add_adjacent_intervals hCostL hCostR]
  have heCL : (fun t => L (w t)) =ᵐ[(volume : Measure ℝ).restrict (Ioc a y)] (fun _ => L vL) :=
    heL.mono (fun _ he => congrArg L he)
  have heCR : (fun t => L (w t)) =ᵐ[(volume : Measure ℝ).restrict (Ioc y b)] (fun _ => L vR) :=
    heR.mono (fun _ he => congrArg L he)
  change (∫ t in a..y, L (w t)) + (∫ t in y..b, L (w t)) = _
  rw [interval_eq_const_of_ae hay.le heCL, interval_eq_const_of_ae hyb.le heCR]


/-- The derivative of an interval primitive agrees almost everywhere with
its integrable speed representative. -/
theorem ae_deriv_eq_of_interval_primitive {a b x : ℝ} {f w : ℝ → ℝ}
    (hab : a ≤ b) (hw : IntervalIntegrable w volume a b)
    (hf : ∀ t ∈ Icc a b, f t = x + ∫ s in a..t, w s) :
    deriv f =ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] w := by
  have hD := hw.ae_hasDerivAt_integral
  rw [uIcc_of_le hab] at hD
  have hnot : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
    ae_mono Measure.restrict_le_self hnot, ae_mono Measure.restrict_le_self hD] with t hmem hne hder
  have ht : t ∈ Icc a b := ⟨hmem.1.le, hmem.2⟩
  have hF := (hder ht a (left_mem_Icc.mpr hab)).const_add x
  have hEq : f =ᶠ[𝓝 t] fun u => x + ∫ s in a..u, w s := by
    filter_upwards [Ioo_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hne)] with u hu
    exact hf u ⟨hu.1.le, hu.2.le⟩
  exact (hF.congr_of_eventuallyEq hEq).deriv

/-- The free path action of an absolutely continuous path on an interval,
expressed using its derivative. -/
def pathAction (W : Weights) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, freePathAction W (deriv f t)

theorem pathAction_eq_of_interval_primitive (W : Weights) {a b x : ℝ} {f w : ℝ → ℝ}
    (hab : a ≤ b) (hw : IntervalIntegrable w volume a b)
    (hf : ∀ t ∈ Icc a b, f t = x + ∫ s in a..t, w s) :
    pathAction W a b f = ∫ t in a..b, freePathAction W (w t) := by
  unfold pathAction
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hab]
  exact (ae_deriv_eq_of_interval_primitive hab hw hf).mono fun _ h => congrArg (freePathAction W) h

/-- Proposition 4.4's unique minimizer, with absolute continuity expressed
by an integrable speed primitive and the action expressed using derivatives. -/
theorem joinedTangentPath_unique_minimizer (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) (f : ℝ → ℝ) :
    let l := leftTangentTilt P z
    let h := rightTangentTilt P z
    let a := curveHeightAtTilt P l
    let b := curveHeightAtTilt P h
    (∃ w : ℝ → ℝ, IntervalIntegrable w volume a b ∧
      (0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] w) ∧
      ∀ t ∈ Icc a b, f t = curveAbscissaAtTilt P l + ∫ s in a..t, w s) →
    f b = curveAbscissaAtTilt P h →
    z.1 ≤ f z.2 →
    pathAction P.weights a b (joinedTangentPath P z) ≤ pathAction P.weights a b f ∧
      (pathAction P.weights a b (joinedTangentPath P z) = pathAction P.weights a b f →
        EqOn f (joinedTangentPath P z) (Icc a b)) := by
  dsimp only
  rintro ⟨w, hw, hn, hf⟩ he ho
  let l := leftTangentTilt P z
  let h := rightTangentTilt P z
  have hl : 0 < l := (leftTangentTilt_spec P hz).1.1
  have hlh : l < h := (leftTangentTilt_spec P hz).1.2.trans (rightTangentTilt_spec P hz).1
  have hab := (curveHeightAtTilt_strictMonoOn P).monotoneOn hl (hl.trans hlh) hlh.le
  obtain ⟨hv, _, hPrim, _, _, hCost⟩ := joinedTangentPath_admissible P hz
  rw [pathAction_eq_of_interval_primitive P.weights hab hw hf,
    pathAction_eq_of_interval_primitive P.weights hab hv hPrim, hCost]
  exact joinedTangentPath_minimal_action P hz f w hw hn hf he ho

/-- The rate is the excess action of the unique constrained minimizer. -/
theorem arcticRate_eq_joinedTangentPath_excess_action (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) :
    let a := curveHeightAtTilt P (leftTangentTilt P z)
    let b := curveHeightAtTilt P (rightTangentTilt P z)
    arcticRate P z =
      pathAction P.weights a b (joinedTangentPath P z) - pathAction P.weights a b (arcticGraph P) := by
  dsimp only
  let l := leftTangentTilt P z
  let h := rightTangentTilt P z
  have hl : 0 < l := (leftTangentTilt_spec P hz).1.1
  have hlh : l < h := (leftTangentTilt_spec P hz).1.2.trans (rightTangentTilt_spec P hz).1
  have hab := (curveHeightAtTilt_strictMonoOn P).monotoneOn hl (hl.trans hlh) hlh.le
  obtain ⟨hv, _, hPrim, _, _, hCost⟩ := joinedTangentPath_admissible P hz
  rw [pathAction_eq_of_interval_primitive P.weights hab hv hPrim, hCost]
  exact arcticRate_eq_excess_tangentAction P hz

end

end SixVertexJams.Probe
