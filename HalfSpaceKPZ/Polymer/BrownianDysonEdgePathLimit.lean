module

public import HalfSpaceKPZ.Polymer.HermitePhysicalToEdgePaths
public import HalfSpaceKPZ.Polymer.BrownianDysonLamperti
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
public import HalfSpaceKPZ.Probability.WeakConvergenceNatProduct

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The Brownian Dyson edge chart on compact path intervals -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def edgeClockRatio (v : ℝ) : ℝ := max (1/2) (1+v)

private theorem edgeClockRatio_pos (v : ℝ) : 0 < edgeClockRatio v := by
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)

private theorem continuous_edgeClockRatio : Continuous edgeClockRatio :=
  continuous_const.max (continuous_const.add continuous_id)

private def edgeLogSlope (v : ℝ) : ℝ :=
  Function.update (fun x ↦ log (edgeClockRatio x) / x) 0 1 v

private theorem continuous_edgeLogSlope : Continuous edgeLogSlope := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst v
    have h : HasDerivAt (fun v : ℝ ↦ log (1+v)) 1 0 := by
      convert (hasDerivAt_log (by norm_num : (1+0:ℝ) ≠ 0)).comp 0
        ((hasDerivAt_id (0:ℝ)).const_add 1) using 1
      <;> norm_num [Function.comp_def]
    have h' : ContinuousAt (Function.update (fun v : ℝ ↦ log (1+v)/v) 0 1) 0 := by
      simpa only [add_zero, log_one, sub_zero] using h.continuousAt_div
    apply h'.congr
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1/2:ℝ) < 0)] with x hx
    by_cases hx₀ : x = 0
    · simp [edgeLogSlope, hx₀]
    · have hx' : (1/2:ℝ) ≤ 1+x := by have := mem_Ioi.mp hx; linarith
      simp only [edgeLogSlope, Function.update_of_ne hx₀, edgeClockRatio, max_eq_right hx']
  · have hc : ContinuousAt (fun x ↦ log (edgeClockRatio x) / x) v :=
      ((continuous_edgeClockRatio.log fun x ↦ (edgeClockRatio_pos x).ne').continuousAt).div
        continuous_id.continuousAt hv
    apply hc.congr
    filter_upwards [eventually_ne_nhds hv] with x hx
    simp [edgeLogSlope, hx]

private def dysonEdgeTime (a y : ℝ) : ℝ := y * edgeLogSlope (2*a*y)

private def dysonEdgeSpace (a y : ℝ) : ℝ := √(edgeClockRatio (2*a*y))

private def dysonEdgeCorrection (a y : ℝ) : ℝ :=
  -(4*y^2) / (dysonEdgeSpace a y+1)^2

private theorem continuous_dysonEdgeTime :
    Continuous (fun p : ℝ × ℝ ↦ dysonEdgeTime p.1 p.2) :=
  continuous_snd.mul (continuous_edgeLogSlope.comp
    ((continuous_fst.const_mul (2:ℝ)).mul continuous_snd))

private theorem continuous_dysonEdgeSpace :
    Continuous (fun p : ℝ × ℝ ↦ dysonEdgeSpace p.1 p.2) :=
  continuous_sqrt.comp (continuous_edgeClockRatio.comp
    ((continuous_fst.const_mul (2:ℝ)).mul continuous_snd))

private theorem continuous_dysonEdgeCorrection :
    Continuous (fun p : ℝ × ℝ ↦ dysonEdgeCorrection p.1 p.2) := by
  unfold dysonEdgeCorrection
  exact ((continuous_snd.pow 2).const_mul 4).neg.div
    ((continuous_dysonEdgeSpace.add_const 1).pow 2)
    (fun _ ↦ pow_ne_zero _ (by unfold dysonEdgeSpace; positivity))

/-- Brownian edge change of chart on an unshifted Hermite edge path.
The time ratio is clipped at one half so this map is defined on the entire
real time axis. It agrees with the Brownian chart on each fixed compact
time interval when the rank is large enough. -/
def brownianDysonEdgeChart {d : ℕ} (a : ℝ) (f : C(Fin (d+1) × ℝ,ℝ)) : C(Fin (d+1) × ℝ,ℝ) :=
  ⟨fun p ↦ dysonEdgeSpace a p.2 * f (p.1,dysonEdgeTime a p.2) + dysonEdgeCorrection a p.2, by
    have h : Continuous (fun p : Fin (d+1) × ℝ ↦ (a,p.2)) :=
      continuous_const.prodMk continuous_snd
    exact ((continuous_dysonEdgeSpace.comp h).mul
      (f.continuous.comp (continuous_fst.prodMk (continuous_dysonEdgeTime.comp h)))).add
      (continuous_dysonEdgeCorrection.comp h)⟩

theorem continuous_brownianDysonEdgeChart (d : ℕ) :
    Continuous (fun p : ℝ × C(Fin (d+1) × ℝ,ℝ) ↦ brownianDysonEdgeChart p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let D := (ℝ × C(Fin (d+1) × ℝ,ℝ)) × (Fin (d+1) × ℝ)
  have h : Continuous (fun q : D ↦ (q.1.1,q.2.2)) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
  have hE : Continuous (fun q : D ↦ q.1.2 (q.2.1,dysonEdgeTime q.1.1 q.2.2)) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_dysonEdgeTime.comp h)))
  exact ((continuous_dysonEdgeSpace.comp h).mul hE).add (continuous_dysonEdgeCorrection.comp h)

@[simp] theorem brownianDysonEdgeChart_zero {d : ℕ} (f : C(Fin (d+1) × ℝ,ℝ)) :
    brownianDysonEdgeChart 0 f = rankedParabolicShift f := by
  ext ⟨i,y⟩
  rw [rankedParabolicShift_apply]
  change dysonEdgeSpace 0 y * f (i,dysonEdgeTime 0 y) + dysonEdgeCorrection 0 y = f (i,y)-y^2
  have ht : dysonEdgeTime 0 y = y := by simp [dysonEdgeTime, edgeLogSlope]
  have hs : dysonEdgeSpace 0 y = 1 := by
    rw [dysonEdgeSpace, edgeClockRatio]
    norm_num
  rw [dysonEdgeCorrection, ht, hs]
  ring

/-- The finite Dyson prefixes in the Brownian edge chart converge in the
compact-open topology to the canonical parabolic Airy prefixes. -/
theorem tendsto_brownianDysonEdgeFiniteRankPathLaw (d : ℕ) :
    Tendsto (fun n ↦ (hermiteFiniteRankPathLaw d n).map
      (brownianDysonEdgeChart (hermiteSoftEdgeTimeMesh (n+1))))
      atTop (𝓝 (parabolicAiryFiniteRankPathLaw d)) := by
  rw [parabolicAiryFiniteRankPathLaw_eq_map]
  refine HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous
    (tendsto_hermiteFiniteRankPathLaw d) _ _ (fun n ↦ ?_)
    (continuous_rankedParabolicShift d).measurable ?_
  · exact ((continuous_brownianDysonEdgeChart d).comp (continuous_const.prodMk continuous_id)).measurable
  · have hSeq : Tendsto (fun n ↦ hermiteSoftEdgeTimeMesh (n+1)) atTop (𝓝 0) := by
      have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa only [hermiteSoftEdgeTimeMesh, Nat.cast_add, Nat.cast_one, Function.comp_def] using
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp hN
    exact ae_of_all _ fun f ↦ by
      have ht := ((continuous_brownianDysonEdgeChart d).continuousAt (x := (0,f))).tendsto.comp
        ((hSeq.comp tendsto_fst).prodMk_nhds tendsto_snd)
      simpa only [Function.comp_def, brownianDysonEdgeChart_zero] using ht



/-- Physical Brownian time in the standard Airy edge chart. -/
@[expose] def standardBrownianEdgeTime (n : ℕ) (y : ℝ) : ℝ :=
  ((n:ℝ)+1)+2*((n:ℝ)+1)^(2/3:ℝ)*y

/-- Remove the deterministic center and tangent line from Brownian edge data. -/
@[expose] def standardBrownianEdgeValue (n : ℕ) (y z : ℝ) : ℝ :=
  ((n:ℝ)+1)^(-(1/3):ℝ)*z-2*((n:ℝ)+1)^(1/3:ℝ)*y-2*((n:ℝ)+1)^(2/3:ℝ)

private theorem dysonEdgeTime_eq_log {a y : ℝ} (ha : 0 < a) (h : 1/2 ≤ 1+2*a*y) :
    a*dysonEdgeTime a y = log (1+2*a*y)/2 := by
  unfold dysonEdgeTime edgeLogSlope
  by_cases hy : y = 0
  · simp [hy]
  · rw [Function.update_of_ne (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hy),
      edgeClockRatio, max_eq_right h]
    field_simp

private theorem dysonEdgeCorrection_eq {a y : ℝ} (ha : 0 < a) (h : 1/2 ≤ 1+2*a*y) :
    dysonEdgeCorrection a y = 2/a^2*(dysonEdgeSpace a y-1-a*y) := by
  let r := dysonEdgeSpace a y
  have hr : 0 ≤ r := sqrt_nonneg _
  have hs : r^2 = 1+2*a*y := by
    dsimp [r, dysonEdgeSpace, edgeClockRatio]
    rw [max_eq_right h, sq_sqrt (by linarith)]
  have he : (r-1)*(r+1) = 2*a*y := by nlinarith only [hs]
  have ha' : a*y = (r-1)*(r+1)/2 := by linarith only [he]
  change -(4*y^2)/(r+1)^2 = _
  field_simp
  change -(4*y^2*a^2) = (r+1)^2*2*(r-1-y*a)
  calc
    _ = -(2*a*y)^2 := by ring
    _ = -((r-1)*(r+1))^2 := by rw [he]
    _ = (r+1)^2*2*(r-1-(r-1)*(r+1)/2) := by ring
    _ = _ := by rw [← ha', mul_comm y a]

/-- On the positive part of the Brownian edge chart away from the clipped
region, the path transformation is exactly Lamperti followed by the
standard Brownian edge centering. -/
theorem brownianDysonEdgeChart_eq_physical_readout (n : ℕ) (f : C(Fin (n+1) × ℝ,ℝ))
    (i : Fin (n+1)) (y : ℝ) (hy : ((n:ℝ)+1)/2 ≤ standardBrownianEdgeTime n y) :
    brownianDysonEdgeChart (hermiteSoftEdgeTimeMesh (n+1)) f (i,y) =
      standardBrownianEdgeValue n y
        (√(standardBrownianEdgeTime n y) *
          hermitePhysicalPaths n f (i,(log (standardBrownianEdgeTime n y)-log ((n:ℝ)+1))/2)) := by
  let N : ℝ := (n:ℝ)+1
  let a := N^(-(1/3):ℝ)
  let b := N^(-(1/6):ℝ)
  let T := standardBrownianEdgeTime n y
  let r := √(T/N)
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := rpow_pos_of_pos hN _
  have hT : 0 < T := (half_pos hN).trans_le hy
  have hA : a = hermiteSoftEdgeTimeMesh (n+1) := by
    simp only [a, N, hermiteSoftEdgeTimeMesh, Nat.cast_add, Nat.cast_one]
  have hB : b = hermiteSoftEdgeSpatialMesh (n+1) := by
    simp only [b, N, hermiteSoftEdgeSpatialMesh, Nat.cast_add, Nat.cast_one]
  have hMul : N^(2/3:ℝ) = a*N := by
    change N^(2/3:ℝ) = N^(-(1/3):ℝ)*N
    calc
      _ = N^(-(1/3):ℝ)*N^(1:ℝ) := by rw [← rpow_add hN]; norm_num
      _ = _ := by rw [rpow_one]
  have hRatio : T/N = 1+2*a*y := by
    change (N+2*N^(2/3:ℝ)*y)/N = _
    rw [hMul]
    field_simp
  have hClip : 1/2 ≤ 1+2*a*y := by
    rw [← hRatio, le_div_iff₀ hN]
    change N/2 ≤ T at hy
    linarith only [hy]
  have hSpace : dysonEdgeSpace a y = r := by
    rw [dysonEdgeSpace, edgeClockRatio, max_eq_right hClip, ← hRatio]
  have hClock : (log T-log N)/2 = a*dysonEdgeTime a y := by
    rw [dysonEdgeTime_eq_log ha hClip, ← hRatio, log_div hT.ne' hN.ne']
  have hSqrt : √N = N^(1/2:ℝ) := sqrt_eq_rpow _
  have hAB : a*b*√N = 1 := by
    unfold a b
    rw [hSqrt, ← rpow_add hN, ← rpow_add hN]
    norm_num
  have hA2 : a*a*N^(2/3:ℝ) = 1 := by
    unfold a
    rw [← rpow_add hN, ← rpow_add hN]
    norm_num
  have hA1 : a*N^(2/3:ℝ) = N^(1/3:ℝ) := by
    unfold a
    rw [← rpow_add hN]
    norm_num
  have hAR : √T = r*√N := by
    dsimp [r]
    rw [sqrt_div hT.le, div_mul_cancel₀ _ (sqrt_pos.mpr hN).ne']
  change dysonEdgeSpace (hermiteSoftEdgeTimeMesh (n+1)) y *
      f (i,dysonEdgeTime (hermiteSoftEdgeTimeMesh (n+1)) y) +
        dysonEdgeCorrection (hermiteSoftEdgeTimeMesh (n+1)) y = _
  rw [← hA, dysonEdgeCorrection_eq ha hClip, hSpace, standardBrownianEdgeValue]
  change r*f (i,dysonEdgeTime a y)+2/a^2*(r-1-a*y) =
    a*(√T * hermitePhysicalPaths n f (i,(log T-log N)/2))-2*N^(1/3:ℝ)*y-2*N^(2/3:ℝ)
  rw [hClock, hermitePhysicalPaths]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.const_apply, ← hA, ← hB]
  rw [mul_div_cancel_left₀ _ ha.ne', hAR, show √(((n+1:ℕ):ℝ)) = √N by simp [N]]
  have hc : 2/a^2 = 2*N^(2/3:ℝ) := by
    apply (div_eq_iff (pow_ne_zero _ ha.ne')).mpr
    rw [pow_two]
    linear_combination -2*hA2
  have hk : a*((r*√N)*(2*√N)) = 2*N^(2/3:ℝ)*r := by
    rw [show a*((r*√N)*(2*√N)) = 2*(a*(√N)^2)*r by ring, sq_sqrt hN.le, ← hMul]
  simp only [hc, ← hA1, mul_add, hk]
  linear_combination -r*f (i,dysonEdgeTime a y)*hAB



/-- Apply the same deterministic Brownian edge change of chart to every
curve of the ranked Hermite family. -/
def rankedBrownianDysonEdgeChart (a : ℝ) (f : ℕ → C(ℝ,ℝ)) : ℕ → C(ℝ,ℝ) :=
  fun i ↦ ⟨fun y ↦ dysonEdgeSpace a y * f i (dysonEdgeTime a y) + dysonEdgeCorrection a y, by
    have h : Continuous (fun y : ℝ ↦ (a,y)) := continuous_const.prodMk continuous_id
    exact ((continuous_dysonEdgeSpace.comp h).mul ((f i).continuous.comp
      (continuous_dysonEdgeTime.comp h))).add (continuous_dysonEdgeCorrection.comp h)⟩

theorem continuous_rankedBrownianDysonEdgeChart (a : ℝ) :
    Continuous (rankedBrownianDysonEdgeChart a) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : (ℕ → C(ℝ,ℝ)) × ℝ ↦ (a,p.2)) :=
    continuous_const.prodMk continuous_snd
  have hE : Continuous (fun p : (ℕ → C(ℝ,ℝ)) × ℝ ↦ p.1 i (dysonEdgeTime a p.2)) :=
    continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk
      (continuous_dysonEdgeTime.comp h))
  exact ((continuous_dysonEdgeSpace.comp h).mul hE).add (continuous_dysonEdgeCorrection.comp h)

/-- Brownian Dyson edge paths, with the finite Hermite family's extension
to a countable rank space. The deterministic time clipping is eventually
inactive on each compact interval. -/
@[expose] def rankedBrownianDysonEdgePathLaw (n : ℕ) :
    ProbabilityMeasure (ℕ → C(ℝ,ℝ)) :=
  hermiteRankedContinuousPathLaw n |>.toProbabilityMeasure.map
    (rankedBrownianDysonEdgeChart (hermiteSoftEdgeTimeMesh (n+1)))

private theorem map_rankedBrownianDysonEdgePathLaw_restrictRankedPaths (d n : ℕ) :
    (rankedBrownianDysonEdgePathLaw n).map (restrictRankedPaths d) =
      (hermiteFiniteRankPathLaw d n).map (brownianDysonEdgeChart (hermiteSoftEdgeTimeMesh (n+1))) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [rankedBrownianDysonEdgePathLaw, hermiteFiniteRankPathLaw]
  simp only [ProbabilityMeasure.toMeasure_map]
  have mC : Measurable (brownianDysonEdgeChart (d := d) (hermiteSoftEdgeTimeMesh (n+1))) :=
    ((continuous_brownianDysonEdgeChart d).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map (measurable_restrictRankedPaths d)
    (continuous_rankedBrownianDysonEdgeChart _).measurable,
    Measure.map_map mC (measurable_restrictRankedPaths d)]
  rfl

/-- The countable ranked Brownian Dyson edge laws converge to the canonical
parabolic Airy path law in the product of compact-open topologies. -/
theorem tendsto_rankedBrownianDysonEdgePathLaw :
    Tendsto rankedBrownianDysonEdgePathLaw atTop (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure) := by
  apply HalfSpaceKPZ.tendsto_probabilityMeasure_natProduct_of_prefix
  intro d
  let R (f : C(Fin (d+1) × ℝ,ℝ)) (i : Fin (d+1)) : C(ℝ,ℝ) :=
    f.comp ⟨fun t ↦ (i,t), continuous_const.prodMk continuous_id⟩
  have cR : Continuous R := continuous_pi fun _ ↦ ContinuousMap.continuous_precomp _
  have he : (fun x (i : Fin (d+1)) ↦ x i.val) = R ∘ restrictRankedPaths d := rfl
  have hMap (ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) :
      ν.map (fun x (i : Fin (d+1)) ↦ x i.val) = (ν.map (restrictRankedPaths d)).map R := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, he]
    rw [Measure.map_map cR.measurable (measurable_restrictRankedPaths d)]
  simp_rw [hMap, map_rankedBrownianDysonEdgePathLaw_restrictRankedPaths]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_brownianDysonEdgeFiniteRankPathLaw d) cR



/-- The ordered finite Dyson density after the usual Brownian spatial
normalization at each time in the edge chart. -/
@[expose] def standardBrownianEdgeGridReadout {k : ℕ} (n : ℕ) (y : Fin (k+1) → ℝ)
    (x : Fin (k+1) → Fin (n+1) → ℝ) : Fin (k+1) → Fin (n+1) → ℝ :=
  fun j i ↦ standardBrownianEdgeValue n (y j) (x j i)

theorem measurable_standardBrownianEdgeGridReadout {k : ℕ} (n : ℕ) (y : Fin (k+1) → ℝ) :
    Measurable (standardBrownianEdgeGridReadout n y) := by
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
  have m : Measurable (fun x : Fin (k+1) → Fin (n+1) → ℝ ↦ x j) := measurable_pi_apply j
  have mi := (measurable_pi_apply i).comp m
  exact ((mi.const_mul _).sub_const _).sub_const _

/-- On every grid where clipping is inactive, the actual ranked Dyson
edge law has precisely the Brownian Dyson density in the original Brownian
times, mapped by the standard Brownian edge spatial normalization. -/
theorem map_rankedBrownianDysonEdgePathLaw_grid_eq {k : ℕ}
    (n : ℕ) (y : Fin (k+1) → ℝ) (hy : StrictMono y)
    (hClip : ∀ j, ((n:ℝ)+1)/2 ≤ standardBrownianEdgeTime n (y j)) :
    (rankedBrownianDysonEdgePathLaw n).toMeasure.map
      (fun f j (i : Fin (n+1)) ↦ f i.rev.val (y j)) =
      ((volume.restrict (strictOUGridChamber (Fin (k+1)) (n+1))).withDensity
        (fun x ↦ ENNReal.ofReal (brownianDysonChainDensity (standardBrownianEdgeTime n ∘ y) x))).map
          (standardBrownianEdgeGridReadout n y) := by
  let T := standardBrownianEdgeTime n ∘ y
  have hT : StrictMono T := by
    intro j k hjk
    unfold T standardBrownianEdgeTime Function.comp
    have hC : 0 < 2*((n:ℝ)+1)^(2/3:ℝ) := by positivity
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hy hjk) hC) _
  have hPos (j : Fin (k+1)) : 0 < T j := (by positivity : 0 < ((n:ℝ)+1)/2).trans_le (hClip j)
  let P (f : C(Fin (n+1) × ℝ,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) := f (i.rev,y j)
  have mP : Measurable P := Measurable.of_eval fun _ ↦
    Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  let L (f : C(Fin (n+1) × ℝ,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) :=
    √(T j)*f (i.rev,log (T j)/2+(-(log ((n:ℝ)+1)/2)))
  have mL : Measurable L := Measurable.of_eval fun _ ↦
    Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).const_mul _
  let R := standardBrownianEdgeGridReadout n y
  have mR : Measurable R := measurable_standardBrownianEdgeGridReadout n y
  have mC : Measurable (brownianDysonEdgeChart (d := n) (hermiteSoftEdgeTimeMesh (n+1))) :=
    ((continuous_brownianDysonEdgeChart n).comp (continuous_const.prodMk continuous_id)).measurable
  have hRead : P ∘ brownianDysonEdgeChart (hermiteSoftEdgeTimeMesh (n+1)) =
      R ∘ L ∘ hermitePhysicalPaths n := by
    funext f j i
    change brownianDysonEdgeChart (hermiteSoftEdgeTimeMesh (n+1)) f (i.rev,y j) =
      standardBrownianEdgeValue n (y j) (√(T j)*hermitePhysicalPaths n f
        (i.rev,log (T j)/2 + (-(log ((n:ℝ)+1)/2))))
    rw [brownianDysonEdgeChart_eq_physical_readout n f i.rev (y j) (hClip j)]
    have he : (log (T j)-log ((n:ℝ)+1))/2 = log (T j)/2 + (-(log ((n:ℝ)+1)/2)) := by ring
    rw [← he]
    rfl
  change Measure.map (P ∘ restrictRankedPaths n) (rankedBrownianDysonEdgePathLaw n).toMeasure = _
  rw [← Measure.map_map mP (measurable_restrictRankedPaths n), ← ProbabilityMeasure.toMeasure_map,
    map_rankedBrownianDysonEdgePathLaw_restrictRankedPaths, ProbabilityMeasure.toMeasure_map,
    Measure.map_map mP mC, hRead, ← Measure.map_map mR (mL.comp (continuous_hermitePhysicalPaths n).measurable),
    ← Measure.map_map mL (continuous_hermitePhysicalPaths n).measurable]
  change Measure.map R ((hermitePhysicalPathLaw n).toMeasure.map L) = _
  rw [map_hermitePhysicalPathLaw_brownianGrid_shift_eq_withDensity n T hT hPos]

end HalfSpaceKPZ.Polymer
