module

public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFirstChaos
public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition
import HalfSpaceKPZ.Probability.BrownianScaling
import HalfSpaceKPZ.Probability.WeakLimitSmallIntervals
import HalfSpaceKPZ.Polymer.AiryTopLineNormalization

/-! # The fluctuation scale of the same-clock tropical comparison -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem map_brownianMelonDriverLaw_scale (c : ℝ≥0) (hc : 0 < c) :
    brownianMelonDriverLaw.map (fun p i ↦ scaledBrownianPath c (p i)) = brownianMelonDriverLaw := by
  unfold brownianMelonDriverLaw
  rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ brownianPathLaw)
    (f := fun _ ↦ scaledBrownianPath c) (fun _ ↦ measurable_scaledBrownianPath c)]
  congr 1
  funext i
  exact (hasLaw_scaledBrownianPath hc).map_eq

/-- The clock dilation of the native maximum uses the same transformed
Brownian array for every terminal time. -/
theorem brownianMelonLastPassage_scaledPath (p : ℕ → C(ℝ≥0,ℝ)) (k : ℕ) {c : ℝ≥0}
    (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    lineEnsembleLastPassage (brownianMelonDriverLines (fun j ↦ scaledBrownianPath c (p j))) 0 k 0 u =
      (c:ℝ)⁻¹*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 ((c:ℝ)^2*u) := by
  have hLines : brownianMelonDriverLines (fun j ↦ scaledBrownianPath c (p j)) =
      lineEnsembleAffineRescale (brownianMelonDriverLines p) 0 ((c:ℝ)^2) (c:ℝ)⁻¹ 0 (fun _ ↦ 0) := by
    funext j
    ext v
    have hv : c^2*v.toNNReal = (((c:ℝ)^2)*v).toNNReal := by
      rw [Real.toNNReal_mul (by positivity),← NNReal.coe_pow,Real.toNNReal_coe]
    simp only [scaledBrownianPath,brownianMelonDriverLines,lineEnsembleAffineRescale,ContinuousMap.coe_mk,
      zero_add,zero_mul,add_zero,hv]
  have hRealC : 0 < (c:ℝ) := by exact_mod_cast hc
  rw [hLines,lineEnsembleLastPassage_affineRescale _ _ (pow_pos hRealC 2) (inv_nonneg.mpr hRealC.le)
    _ _ _ _ hu]
  simp only [zero_mul,mul_zero,add_zero,zero_add]

/-- Exact Brownian scaling of the entire native last-passage value at
each fixed width. -/
theorem map_brownianMelonLastPassage_duration_scale (k : ℕ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    brownianMelonDriverLaw.map (fun p ↦ lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 t) =
      brownianMelonDriverLaw.map (fun p ↦ sqrt (t/u)*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 u) := by
  let c : ℝ≥0 := (sqrt (t/u)).toNNReal
  have hs : 0 < sqrt (t/u) := sqrt_pos.mpr (div_pos ht hu)
  have hc : 0 < c := Real.toNNReal_pos.mpr hs
  have hcR : (c:ℝ) = sqrt (t/u) := Real.coe_toNNReal _ hs.le
  have hcSq : (c:ℝ)^2*u = t := by rw [hcR,sq_sqrt (div_nonneg ht.le hu.le),div_mul_cancel₀ _ hu.ne']
  let C (p : ℕ → C(ℝ≥0,ℝ)) (j : ℕ) := scaledBrownianPath c (p j)
  let F (p : ℕ → C(ℝ≥0,ℝ)) := sqrt (t/u)*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 u
  have mC : Measurable C := Measurable.of_eval fun j ↦ (measurable_scaledBrownianPath c).comp (measurable_pi_apply j)
  have mF : Measurable F := (measurable_brownianMelonDriverLastPassage k 0 u).const_mul _
  have hRealC : 0 < (c:ℝ) := by exact_mod_cast hc
  have hFC : F ∘ C = fun p ↦ lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 t := by
    funext p
    change sqrt (t/u)*lineEnsembleLastPassage (brownianMelonDriverLines (fun j ↦ scaledBrownianPath c (p j))) 0 k 0 u = _
    rw [brownianMelonLastPassage_scaledPath p k hc hu.le,hcSq,← hcR,mul_inv_cancel_left₀ hRealC.ne']
  change _ = brownianMelonDriverLaw.map F
  rw [← hFC,← Measure.map_map mF mC,map_brownianMelonDriverLaw_scale c hc]

/-- A factor between the melon fluctuations and the actual O’Connell–Yor
height scale, when the exponent, width and clock of the original
positive-temperature partition are left in place. -/
@[expose] def oySameClockTropicalHeightFactor (N k : ℕ) (T : ℝ) : ℝ :=
  oyDiffusiveTemperature N*sqrt (T/((k:ℝ)+1))*((k:ℝ)+1)^(1/3:ℝ)/landscapeSHEInverseTemperature T

theorem oySameClockTropicalHeightFactor_formula {N k : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    oySameClockTropicalHeightFactor N k T =
      (2:ℝ)^(1/3:ℝ)*(N:ℝ)^(1/4:ℝ)*T^(1/6:ℝ)*((k:ℝ)+1)^(-(1/6):ℝ) := by
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let w : ℝ := (k:ℝ)+1
  have hw : 0 < w := by unfold w; positivity
  have hD : oyDiffusiveTemperature N = (N:ℝ)^(1/4:ℝ) := by
    rw [oyDiffusiveTemperature,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hNr.le]
    norm_num
  have hS : sqrt (T/w)*w^(1/3:ℝ) = T^(1/2:ℝ)*w^(-(1/6):ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow hT.le hw.le,div_eq_mul_inv,← Real.rpow_neg hw.le,mul_assoc,
      ← Real.rpow_add hw]
    norm_num
  have hP : T^(1/2:ℝ)/T^(1/3:ℝ) = T^(1/6:ℝ) := by
    rw [← Real.rpow_sub hT]
    norm_num
  change oyDiffusiveTemperature N*sqrt (T/w)*w^(1/3:ℝ)/landscapeSHEInverseTemperature T = _
  rw [hD,mul_assoc,hS,landscapeSHEInverseTemperature,div_div_eq_mul_div,← hP]
  ring

theorem tendsto_oySameClockTropicalHeightFactor {N k : ℕ → ℕ} {T : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hT : ∀ n, 0 < T n)
    (hWidth : ∀ᶠ n in atTop, (k n:ℝ)+1 ≤ 2*(N n:ℝ)*T n) :
    Tendsto (fun n ↦ oySameClockTropicalHeightFactor (N n) (k n) (T n)) atTop atTop := by
  have hR : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hC : 0 < (2:ℝ)^(1/6:ℝ) := Real.rpow_pos_of_pos two_pos _
  refine tendsto_atTop_mono' _ ?_ (((tendsto_rpow_atTop (by norm_num : 0 < (1/12:ℝ))).comp hR).const_mul_atTop hC)
  filter_upwards [hWidth,hN.eventually_gt_atTop 0] with n hw hNn
  let w : ℝ := (k n:ℝ)+1
  let s := (N n:ℝ)
  let t := T n
  have hs : 0 < s := Nat.cast_pos.mpr hNn
  have ht : 0 < t := hT n
  have hW : 0 < w := by unfold w; positivity
  rw [oySameClockTropicalHeightFactor_formula hNn ht]
  have hPow : w^(-(1/6):ℝ) ≥ (2*s*t)^(-(1/6):ℝ) :=
    Real.rpow_le_rpow_of_nonpos hW hw (by norm_num)
  have hMul := mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ (2:ℝ)^(1/3:ℝ)*s^(1/4:ℝ)*t^(1/6:ℝ))
  have hEq : (2:ℝ)^(1/3:ℝ)*s^(1/4:ℝ)*t^(1/6:ℝ)*(2*s*t)^(-(1/6):ℝ) = (2:ℝ)^(1/6:ℝ)*s^(1/12:ℝ) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 2*s) ht.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le]
    calc
      _ = ((2:ℝ)^(1/3:ℝ)*2^(-(1/6):ℝ))*(s^(1/4:ℝ)*s^(-(1/6):ℝ))*(t^(1/6:ℝ)*t^(-(1/6):ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add two_pos,← Real.rpow_add hs,← Real.rpow_add ht]
        norm_num
  rw [hEq] at hMul
  exact hMul

private theorem map_parabolicAiryRankedPathLaw_topOrigin :
    parabolicAiryRankedPathLaw.map (fun f : ℕ → C(ℝ,ℝ) ↦ f 0 0) = gueTracyWidomMeasure := by
  let E (f : ℝ → ℝ) := f 0
  have mE : Measurable E := measurable_pi_apply 0
  have mS : Measurable stationaryTopLineOfParabolicEnsemble := Measurable.of_eval fun y ↦
    ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply (0:ℕ))).add_const _
  have hEq : E ∘ stationaryTopLineOfParabolicEnsemble = fun f ↦ f 0 0 := by
    funext f
    simp [E,stationaryTopLineOfParabolicEnsemble]
  rw [← hEq,← Measure.map_map mE mS,parabolicAiryRankedPathLaw_map_stationaryTopLine]
  exact airyTopLineProcessLaw_map_eval_single 0

/-- The unmodified same-clock Brownian maximum cannot approximate the
KPZ-scale free energy even at one atom. After every deterministic
recentering its probability in a fixed bounded window tends to zero. -/
theorem tendsto_sameClockTropicalOY_measure_abs_le
    {N k : ℕ → ℕ} {T : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hk : Tendsto k atTop atTop)
    (hT : ∀ n, 0 < T n) (hWidth : ∀ᶠ n in atTop, (k n:ℝ)+1 ≤ 2*(N n:ℝ)*T n)
    (b : ℕ → ℝ) (M : ℝ) :
    Tendsto (fun n ↦ brownianMelonDriverLaw {p |
      |oyDiffusiveTemperature (N n)*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 (k n) 0 (T n)/
        landscapeSHEInverseTemperature (T n)+b n| ≤ M}) atTop (𝓝 0) := by
  let E (f : ℕ → C(ℝ,ℝ)) := f 0 0
  have hE : Continuous E := (continuous_eval_const (0:ℝ)).comp (continuous_apply (0:ℕ))
  let μ (n : ℕ) := (standardAiryEdgeBrownianMelonLaw (k n)).map E
  let ν : ProbabilityMeasure ℝ := ⟨gueTracyWidomMeasure,inferInstance⟩
  have hν : parabolicAiryRankedPathLaw.toProbabilityMeasure.map E = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact map_parabolicAiryRankedPathLaw_topOrigin
  have hμ : Tendsto μ atTop (𝓝 ν) := by
    rw [← hν]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (tendsto_standardAiryEdgeBrownianMelonLaw.comp hk) hE
  let w (n : ℕ) : ℝ := (k n:ℝ)+1
  let a (n : ℕ) := oySameClockTropicalHeightFactor (N n) (k n) (T n)
  let c (n : ℕ) := b n+a n*(2*(w n)^(2/3:ℝ))
  have ha : Tendsto a atTop atTop := tendsto_oySameClockTropicalHeightFactor hN hT hWidth
  have h := tendsto_measure_abs_affine_le_of_atomless_weakLimit hμ gueTracyWidomMeasure_singleton ha c M
  apply h.congr
  intro n
  let S := {z : ℝ | |a n*z+c n| ≤ M}
  have mS : MeasurableSet S := (isClosed_le ((continuous_id.const_mul (a n)).add continuous_const).abs continuous_const).measurableSet
  let P := brownianMelonRescaledPaths (k n) (w n) (2*(w n)^(2/3:ℝ)) ((w n)^(-(1/3):ℝ))
    (-2*(w n)^(1/3:ℝ)) (-2*(w n)^(2/3:ℝ))
  have mP : Measurable P := measurable_brownianMelonRescaledPaths ..
  have hw : 0 < w n := by unfold w; positivity
  let L (t : ℝ) (p : ℕ → C(ℝ≥0,ℝ)) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 (k n) 0 t
  have mL (t : ℝ) : Measurable (L t) := measurable_brownianMelonDriverLastPassage ..
  let B (z : ℝ) := oyDiffusiveTemperature (N n)*z/landscapeSHEInverseTemperature (T n)+b n
  let J := {z : ℝ | |B z| ≤ M}
  have mJ : MeasurableSet J := by
    have hB : Continuous B := by unfold B; fun_prop
    exact (isClosed_le hB.abs continuous_const).measurableSet
  change (μ n : Measure ℝ) S = brownianMelonDriverLaw (L (T n) ⁻¹' J)
  rw [← Measure.map_apply (mL (T n)) mJ,map_brownianMelonLastPassage_duration_scale _ (hT n) hw,
    Measure.map_apply ((mL (w n)).const_mul _) mJ]
  change ((brownianMelonDriverLaw.map P).map E) S = _
  rw [Measure.map_map hE.measurable mP,Measure.map_apply (hE.measurable.comp mP) mS]
  apply measure_congr
  filter_upwards [ae_brownianMelonRescaledPaths_top (k n) (w n) (2*(w n)^(2/3:ℝ)) ((w n)^(-(1/3):ℝ))
    (-2*(w n)^(1/3:ℝ)) (-2*(w n)^(2/3:ℝ)) 0 (by simpa only [mul_zero,add_zero] using hw.le)] with p hp
  have hP : E (P p) = (w n)^(-(1/3):ℝ)*L (w n) p-2*(w n)^(2/3:ℝ) := by
    simpa only [P,E,L,mul_zero,add_zero,sub_eq_add_neg,neg_mul] using hp
  change (|a n*E (P p)+c n| ≤ M) ↔ (|B (sqrt (T n/w n)*L (w n) p)| ≤ M)
  have hPow : (w n)^(1/3:ℝ)*(w n)^(-(1/3):ℝ) = 1 := by
    rw [← Real.rpow_add hw]
    norm_num
  have hB : a n*E (P p)+c n = B (sqrt (T n/w n)*L (w n) p) := by
    rw [hP]
    dsimp only [c,a,B,oySameClockTropicalHeightFactor,w]
    unfold w at hPow
    calc
      _ = (oyDiffusiveTemperature (N n)*sqrt (T n/((k n:ℝ)+1))/landscapeSHEInverseTemperature (T n))*
          (((k n:ℝ)+1)^(1/3:ℝ)*((k n:ℝ)+1)^(-(1/3):ℝ))*L ((k n:ℝ)+1) p+b n := by ring
      _ = _ := by rw [hPow,mul_one]; ring
  rw [hB]

/-- The probability that a tight comparison field lies within any fixed
scaled distance of the recentered same-clock Brownian maximum vanishes.
This bound holds under any dependence on the Brownian drivers. -/
theorem tendsto_sameClockTropicalOY_measure_abs_sub_le
    {N k : ℕ → ℕ} {T : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hk : Tendsto k atTop atTop)
    (hT : ∀ n, 0 < T n) (hWidth : ∀ᶠ n in atTop, (k n:ℝ)+1 ≤ 2*(N n:ℝ)*T n)
    (F : ℕ → (ℕ → C(ℝ≥0,ℝ)) → ℝ)
    (hF : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℝ, ∀ᶠ n in atTop, brownianMelonDriverLaw {p | A < |F n p|} ≤ ε)
    (b : ℕ → ℝ) (M : ℝ) :
    Tendsto (fun n ↦ brownianMelonDriverLaw {p |
      |oyDiffusiveTemperature (N n)*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 (k n) 0 (T n)/
        landscapeSHEInverseTemperature (T n)+b n-F n p| ≤ M}) atTop (𝓝 0) := by
  let G (n : ℕ) (p : ℕ → C(ℝ≥0,ℝ)) :=
    oyDiffusiveTemperature (N n)*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 (k n) 0 (T n)/
      landscapeSHEInverseTemperature (T n)+b n
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hHalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨A,hA⟩ := hF (ε/2) hHalf
  have hG := ENNReal.tendsto_nhds_zero.mp
    (tendsto_sameClockTropicalOY_measure_abs_le hN hk hT hWidth b (M+A)) (ε/2) hHalf
  filter_upwards [hA,hG] with n hnA hnG
  have hBound : {p | |G n p-F n p| ≤ M} ⊆ {p | A < |F n p|} ∪ {p | |G n p| ≤ M+A} := by
    intro p hp
    by_cases h : A < |F n p|
    · exact Or.inl h
    · apply Or.inr
      have hTriangle := abs_add_le (G n p-F n p) (F n p)
      rw [sub_add_cancel] at hTriangle
      exact hTriangle.trans (add_le_add hp (le_of_not_gt h))
  exact ((measure_mono hBound).trans (measure_union_le _ _)).trans
    ((add_le_add hnA hnG).trans_eq (ENNReal.add_halves _))

end HalfSpaceKPZ.Polymer
