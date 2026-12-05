module

public import HalfSpaceKPZ.Polymer.OConnellYorTropicalComparisonScale
import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
import HalfSpaceKPZ.Probability.BrownianScaling

/-! # Collapse of the same-clock Brownian melon terminal readouts -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The O’Connell–Yor unit-speed spatial chart viewed in natural
Brownian melon edge times, using the original physical clock. -/
@[expose] def oySameClockTropicalTimeFactor (N k : ℕ) (T : ℝ) : ℝ :=
  ((2:ℝ)^(1/3:ℝ)/2)*(((k:ℝ)+1)/T)^(1/3:ℝ)/sqrt (N:ℝ)

theorem oySameClockTropicalTimeFactor_clock (N k : ℕ) {T : ℝ} (hT : 0 < T) (y : ℝ) :
    T/((k:ℝ)+1)*(((k:ℝ)+1)+2*((k:ℝ)+1)^(2/3:ℝ)*(oySameClockTropicalTimeFactor N k T*y)) =
      T+landscapeSHESpatialScale T*y/sqrt (N:ℝ) := by
  let w : ℝ := (k:ℝ)+1
  have hw : 0 < w := by unfold w; positivity
  have hW : w^(2/3:ℝ)*w^(1/3:ℝ) = w := by
    rw [← Real.rpow_add hw]
    norm_num
  have hP : T/T^(1/3:ℝ) = T^(2/3:ℝ) := by
    calc
      _ = T^(1:ℝ)/T^(1/3:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hT]; norm_num
  change T/w*(w+2*w^(2/3:ℝ)*(oySameClockTropicalTimeFactor N k T*y)) = _
  have hF : oySameClockTropicalTimeFactor N k T =
      ((2:ℝ)^(1/3:ℝ)/2)*(w^(1/3:ℝ)/T^(1/3:ℝ))/sqrt (N:ℝ) := by
    unfold oySameClockTropicalTimeFactor
    rw [Real.div_rpow hw.le hT.le]
  rw [hF,landscapeSHESpatialScale,← hP,mul_add,div_mul_cancel₀ _ hw.ne']
  have hProd : T/w*(2*w^(2/3:ℝ)*(((2:ℝ)^(1/3:ℝ)/2)*
      (w^(1/3:ℝ)/T^(1/3:ℝ))/sqrt (N:ℝ)*y)) =
      (2:ℝ)^(1/3:ℝ)*(T/T^(1/3:ℝ))*y/sqrt (N:ℝ) := by
    calc
      _ = ((w^(2/3:ℝ)*w^(1/3:ℝ))/w)*((2:ℝ)^(1/3:ℝ)*(T/T^(1/3:ℝ))*y/sqrt (N:ℝ)) := by ring
      _ = _ := by rw [hW,div_self hw.ne',one_mul]
  rw [hProd]

/-- The raw Brownian reference in the O’Connell–Yor clock and height
units, with the natural Brownian melon tangent subtracted. -/
@[expose] def oySameClockTropicalCentered (N k : ℕ) (T y : ℝ) (p : ℕ → C(ℝ≥0,ℝ)) : ℝ :=
  let w : ℝ := (k:ℝ)+1
  let u := oySameClockTropicalTimeFactor N k T*y
  oyDiffusiveTemperature N*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0
    (T+landscapeSHESpatialScale T*y/sqrt (N:ℝ))/landscapeSHEInverseTemperature T-
      oySameClockTropicalHeightFactor N k T*(2*w^(1/3:ℝ)*u+2*w^(2/3:ℝ))

/-- Both O’Connell–Yor terminal clocks are represented jointly by the
same scaled Brownian melon, with the exact tangent correction. -/
theorem map_oySameClockTropicalCentered_pair (N k : ℕ) {T : ℝ} (hT : 0 < T) (y : Fin 2 → ℝ)
    (hy : ∀ i, 0 ≤ T+landscapeSHESpatialScale T*y i/sqrt (N:ℝ)) :
    brownianMelonDriverLaw.map (fun p i ↦ oySameClockTropicalCentered N k T (y i) p) =
      ((standardAiryEdgeBrownianMelonLaw k).map (fun f i ↦ oySameClockTropicalHeightFactor N k T*
        f 0 (oySameClockTropicalTimeFactor N k T*y i))).toMeasure := by
  let w : ℝ := (k:ℝ)+1
  let u (i : Fin 2) := oySameClockTropicalTimeFactor N k T*y i
  let τ (i : Fin 2) := w+2*w^(2/3:ℝ)*u i
  let a := oySameClockTropicalHeightFactor N k T
  let P := brownianMelonRescaledPaths k w (2*w^(2/3:ℝ)) (w^(-(1/3):ℝ)) (-2*w^(1/3:ℝ)) (-2*w^(2/3:ℝ))
  let F (f : ℕ → C(ℝ,ℝ)) (i : Fin 2) := a*f 0 (u i)
  have hw : 0 < w := by unfold w; positivity
  have hτ (i : Fin 2) : 0 ≤ τ i := by
    have h := (oySameClockTropicalTimeFactor_clock N k hT (y i)).trans_ge (hy i)
    exact nonneg_of_mul_nonneg_right h (div_pos hT hw)
  let c : ℝ≥0 := (sqrt (T/w)).toNNReal
  have hc0 : 0 < sqrt (T/w) := sqrt_pos.mpr (div_pos hT hw)
  have hc : 0 < c := Real.toNNReal_pos.mpr hc0
  have hcR : (c:ℝ) = sqrt (T/w) := Real.coe_toNNReal _ hc0.le
  have hcSq (i : Fin 2) : (c:ℝ)^2*τ i = T+landscapeSHESpatialScale T*y i/sqrt (N:ℝ) := by
    rw [hcR,sq_sqrt (div_nonneg hT.le hw.le)]
    exact oySameClockTropicalTimeFactor_clock N k hT (y i)
  let C (p : ℕ → C(ℝ≥0,ℝ)) (j : ℕ) := scaledBrownianPath c (p j)
  have mC : Measurable C := Measurable.of_eval fun j ↦ (measurable_scaledBrownianPath c).comp (measurable_pi_apply j)
  let G (p : ℕ → C(ℝ≥0,ℝ)) (i : Fin 2) :=
    a*(w^(-(1/3):ℝ)*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 (τ i)-
      (2*w^(1/3:ℝ)*u i+2*w^(2/3:ℝ)))
  have mG : Measurable G := Measurable.of_eval fun i ↦
    (((measurable_brownianMelonDriverLastPassage k 0 (τ i)).const_mul _).sub_const _).const_mul _
  have mF : Measurable F := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval (u i)).comp (measurable_pi_apply (0:ℕ))).const_mul a
  have hFac : a*w^(-(1/3):ℝ)*(c:ℝ)⁻¹ = oyDiffusiveTemperature N/landscapeSHEInverseTemperature T := by
    have hW : w^(1/3:ℝ)*w^(-(1/3):ℝ) = 1 := by rw [← Real.rpow_add hw]; norm_num
    have hC : sqrt (T/w)*(c:ℝ)⁻¹ = 1 := by rw [← hcR,mul_inv_cancel₀ (by exact_mod_cast hc.ne')]
    dsimp only [a,oySameClockTropicalHeightFactor]
    change ((oyDiffusiveTemperature N*sqrt (T/w)*w^(1/3:ℝ))/landscapeSHEInverseTemperature T)*
      w^(-(1/3):ℝ)*(c:ℝ)⁻¹ = _
    calc
      _ = (oyDiffusiveTemperature N/landscapeSHEInverseTemperature T)*
          (w^(1/3:ℝ)*w^(-(1/3):ℝ))*(sqrt (T/w)*(c:ℝ)⁻¹) := by ring
      _ = _ := by rw [hW,hC,mul_one,mul_one]
  have hLaw : (fun p i ↦ oySameClockTropicalCentered N k T (y i) p) = G ∘ C := by
    funext p i
    change _ = a*(w^(-(1/3):ℝ)*lineEnsembleLastPassage (brownianMelonDriverLines
      (fun j ↦ scaledBrownianPath c (p j))) 0 k 0 (τ i)-(2*w^(1/3:ℝ)*u i+2*w^(2/3:ℝ)))
    rw [brownianMelonLastPassage_scaledPath p k hc (hτ i),hcSq i]
    rw [mul_sub,← mul_assoc a,← mul_assoc,hFac]
    unfold oySameClockTropicalCentered
    simp only [w,u,a,div_mul_eq_mul_div,mul_comm (oyDiffusiveTemperature N)]
  have hG : G =ᵐ[brownianMelonDriverLaw] F ∘ P := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_brownianMelonRescaledPaths_top k w (2*w^(2/3:ℝ))
      (w^(-(1/3):ℝ)) (-2*w^(1/3:ℝ)) (-2*w^(2/3:ℝ)) (u i) (hτ i)] with p hP
    funext i
    change _ = a*P p 0 (u i)
    rw [show P p 0 (u i) = _ from hP i]
    unfold G τ
    ring
  rw [hLaw,← Measure.map_map mG mC,map_brownianMelonDriverLaw_scale c hc,Measure.map_congr hG]
  rw [ProbabilityMeasure.toMeasure_map]
  change brownianMelonDriverLaw.map (F ∘ P) = (brownianMelonDriverLaw.map P).map F
  exact (Measure.map_map mF (measurable_brownianMelonRescaledPaths ..)).symm

theorem tendsto_oySameClockTropicalTimeFactor {N k : ℕ → ℕ} {T : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hT : ∀ n, 0 < T n)
    (hWidth : ∀ᶠ n in atTop, (k n:ℝ)+1 ≤ 2*(N n:ℝ)*T n) :
    Tendsto (fun n ↦ oySameClockTropicalTimeFactor (N n) (k n) (T n)) atTop (𝓝 0) := by
  let b : ℝ := (2:ℝ)^(1/3:ℝ)
  have hB : 0 < b := Real.rpow_pos_of_pos two_pos _
  have hR : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have h := (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : 0 < (1/6:ℝ))).comp hR)).const_mul (b/2*b)
  simp only [Function.comp_def,mul_zero] at h
  have hNonneg (n : ℕ) : 0 ≤ oySameClockTropicalTimeFactor (N n) (k n) (T n) := by
    unfold oySameClockTropicalTimeFactor
    exact div_nonneg (mul_nonneg (div_nonneg hB.le (by norm_num))
      (Real.rpow_nonneg (div_nonneg (by positivity) (hT n).le) _)) (sqrt_nonneg _)
  refine squeeze_zero' (.of_forall hNonneg) ?_ h
  filter_upwards [hWidth,hN.eventually_gt_atTop 0] with n hw hn
  let s : ℝ := N n
  have hs : 0 < s := Nat.cast_pos.mpr hn
  have hPow : (((k n:ℝ)+1)/T n)^(1/3:ℝ) ≤ (2*s)^(1/3:ℝ) :=
    Real.rpow_le_rpow (div_nonneg (by positivity) (hT n).le) ((div_le_iff₀ (hT n)).mpr hw) (by norm_num)
  have hM := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ b/2)) (sqrt_nonneg s)
  change (b/2)*(((k n:ℝ)+1)/T n)^(1/3:ℝ)/sqrt s ≤ (b/2*b)*(s^(1/6:ℝ))⁻¹
  refine hM.trans_eq ?_
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hs.le,Real.sqrt_eq_rpow]
  have hS : s^(1/3:ℝ)/s^(1/2:ℝ) = (s^(1/6:ℝ))⁻¹ := by
    rw [← Real.rpow_sub hs,← Real.rpow_neg hs.le]
    norm_num
  change (b/2)*(b*s^(1/3:ℝ))/s^(1/2:ℝ) = _
  rw [← mul_assoc,mul_div_assoc,hS]

/-- At the Brownian melon height scale the two O’Connell–Yor terminal
readouts merge, even if their scaled terminal locations are distinct. -/
theorem tendsto_sameClockTropicalOY_pair_diagonal
    {N k : ℕ → ℕ} {T : ℕ → ℝ} (hN : Tendsto N atTop atTop) (hk : Tendsto k atTop atTop)
    (hT : ∀ n, 0 < T n) (hWidth : ∀ᶠ n in atTop, (k n:ℝ)+1 ≤ 2*(N n:ℝ)*T n) (y : Fin 2 → ℝ) :
    Tendsto (fun n ↦ (standardAiryEdgeBrownianMelonLaw (k n)).map
      (fun f ↦ fun i : Fin 2 ↦ f 0 (oySameClockTropicalTimeFactor (N n) (k n) (T n)*y i))) atTop
      (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (fun f ↦ fun _ : Fin 2 ↦ f 0 0))) := by
  let a (n : ℕ) := oySameClockTropicalTimeFactor (N n) (k n) (T n)
  let F (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (i : Fin 2) := f 0 (a n*y i)
  let G (f : ℕ → C(ℝ,ℝ)) (_ : Fin 2) := f 0 0
  have mF (n : ℕ) : Measurable (F n) := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (a n*y i)).comp (measurable_pi_apply 0)
  have mG : Measurable G := Measurable.of_eval fun _ ↦
    (ContinuousMap.measurable_eval (0:ℝ)).comp (measurable_pi_apply 0)
  apply tendsto_probabilityMeasure_map_of_ae_varying_continuous
    (tendsto_standardAiryEdgeBrownianMelonLaw.comp hk) F G mF mG
  refine ae_of_all _ fun f ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  have ha := tendsto_oySameClockTropicalTimeFactor hN hT hWidth
  have ht : Tendsto (fun p : ℕ × (ℕ → C(ℝ,ℝ)) ↦ a p.1*y i) (atTop ×ˢ 𝓝 f) (𝓝 0) := by
    simpa only [a,Function.comp_def,zero_mul] using (ha.comp tendsto_fst).mul_const (y i)
  have hRow : Tendsto (fun p : ℕ × (ℕ → C(ℝ,ℝ)) ↦ p.2 0) (atTop ×ˢ 𝓝 f) (𝓝 (f 0)) :=
    (continuous_apply (0:ℕ)).continuousAt.tendsto.comp tendsto_snd
  exact continuous_eval.continuousAt.tendsto.comp (hRow.prodMk_nhds ht)

/-- The width ratio for the Brownian melon reference that uses the
same duration and exponent and matches both physical Airy scales. -/
@[expose] def oyTropicalMatchingWidthRatio (N k : ℕ) (T : ℝ) : ℝ :=
  ((k:ℝ)+1)/(4*(N:ℝ)^(3/2:ℝ)*T)

theorem oySameClockTropicalHeightFactor_eq_matchingWidthRatio {N k : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) : oySameClockTropicalHeightFactor N k T =
      (oyTropicalMatchingWidthRatio N k T)^(-(1/6):ℝ) := by
  let s : ℝ := N
  let w : ℝ := (k:ℝ)+1
  have hs : 0 < s := Nat.cast_pos.mpr hN
  have hw : 0 < w := by unfold w; positivity
  have h4 : (4:ℝ)^(1/6:ℝ) = (2:ℝ)^(1/3:ℝ) := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hW : (4*s^(3/2:ℝ)*T)^(1/6:ℝ) = (2:ℝ)^(1/3:ℝ)*s^(1/4:ℝ)*T^(1/6:ℝ) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 4*s^(3/2:ℝ)) hT.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4)
      (Real.rpow_nonneg hs.le _),h4,← Real.rpow_mul hs.le]
    norm_num
  rw [oySameClockTropicalHeightFactor_formula hN hT]
  change (2:ℝ)^(1/3:ℝ)*s^(1/4:ℝ)*T^(1/6:ℝ)*w^(-(1/6):ℝ) = (w/(4*s^(3/2:ℝ)*T))^(-(1/6):ℝ)
  rw [Real.rpow_neg (div_nonneg hw.le (by positivity)),Real.div_rpow hw.le (by positivity),inv_div,hW,
    Real.rpow_neg hw.le]
  exact (div_eq_mul_inv _ _).symm

theorem oySameClockTropicalTimeFactor_eq_matchingWidthRatio {N k : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) : oySameClockTropicalTimeFactor N k T =
      (oyTropicalMatchingWidthRatio N k T)^(1/3:ℝ) := by
  let s : ℝ := N
  let w : ℝ := (k:ℝ)+1
  let b : ℝ := (2:ℝ)^(1/3:ℝ)
  have hs : 0 < s := Nat.cast_pos.mpr hN
  have hw : 0 < w := by unfold w; positivity
  have hb : 0 < b := Real.rpow_pos_of_pos two_pos _
  have hb3 : b^3 = 2 := by
    unfold b
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h4 : (4:ℝ)^(1/3:ℝ) = b^2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    unfold b
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hW : (4*s^(3/2:ℝ)*T)^(1/3:ℝ) = b^2*sqrt s*T^(1/3:ℝ) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 4*s^(3/2:ℝ)) hT.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4)
      (Real.rpow_nonneg hs.le _),h4,Real.sqrt_eq_rpow,← Real.rpow_mul hs.le]
    norm_num
  change b/2*(w/T)^(1/3:ℝ)/sqrt s = (w/(4*s^(3/2:ℝ)*T))^(1/3:ℝ)
  rw [Real.div_rpow hw.le hT.le,Real.div_rpow hw.le (by positivity),hW,← hb3]
  field_simp [hb.ne',(sqrt_pos.mpr hs).ne',(Real.rpow_pos_of_pos hT (1/3:ℝ)).ne']

/-- At the matched reference width, both chart factors tend to one.
The resulting two-terminal Brownian reference has the exact Airy pair
law in the common space and height units. -/
theorem tendsto_oyMatchedWidthTropical_pair {N k : ℕ → ℕ} {T : ℕ → ℝ}
    (hN : ∀ n, 0 < N n) (hk : Tendsto k atTop atTop) (hT : ∀ n, 0 < T n)
    (hWidth : Tendsto (fun n ↦ oyTropicalMatchingWidthRatio (N n) (k n) (T n)) atTop (𝓝 1))
    (y : Fin 2 → ℝ) :
    Tendsto (fun n ↦ (standardAiryEdgeBrownianMelonLaw (k n)).map
      (fun f i ↦ oySameClockTropicalHeightFactor (N n) (k n) (T n)*
        f 0 (oySameClockTropicalTimeFactor (N n) (k n) (T n)*y i))) atTop
      (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (fun f i ↦ f 0 (y i)))) := by
  let A (n : ℕ) := oySameClockTropicalHeightFactor (N n) (k n) (T n)
  let B (n : ℕ) := oySameClockTropicalTimeFactor (N n) (k n) (T n)
  let F (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (i : Fin 2) := A n*f 0 (B n*y i)
  let G (f : ℕ → C(ℝ,ℝ)) (i : Fin 2) := f 0 (y i)
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa only [A,oySameClockTropicalHeightFactor_eq_matchingWidthRatio (hN _) (hT _),Function.comp_def,Real.one_rpow] using
      ((Real.continuousAt_rpow_const 1 (-(1/6):ℝ) (Or.inl one_ne_zero)).tendsto.comp hWidth)
  have hB : Tendsto B atTop (𝓝 1) := by
    simpa only [B,oySameClockTropicalTimeFactor_eq_matchingWidthRatio (hN _) (hT _),Function.comp_def,Real.one_rpow] using
      ((Real.continuousAt_rpow_const 1 (1/3:ℝ) (Or.inl one_ne_zero)).tendsto.comp hWidth)
  have mF (n : ℕ) : Measurable (F n) := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval (B n*y i)).comp (measurable_pi_apply (0:ℕ))).const_mul (A n)
  have mG : Measurable G := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (y i)).comp (measurable_pi_apply 0)
  apply tendsto_probabilityMeasure_map_of_ae_varying_continuous
    (tendsto_standardAiryEdgeBrownianMelonLaw.comp hk) F G mF mG
  refine ae_of_all _ fun f ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  have ht : Tendsto (fun p : ℕ × (ℕ → C(ℝ,ℝ)) ↦ B p.1*y i) (atTop ×ˢ 𝓝 f) (𝓝 (y i)) := by
    simpa only [Function.comp_def,one_mul] using (hB.comp tendsto_fst).mul_const (y i)
  have hRow : Tendsto (fun p : ℕ × (ℕ → C(ℝ,ℝ)) ↦ p.2 0) (atTop ×ˢ 𝓝 f) (𝓝 (f 0)) :=
    (continuous_apply (0:ℕ)).continuousAt.tendsto.comp tendsto_snd
  have hEval := continuous_eval.continuousAt.tendsto.comp (hRow.prodMk_nhds ht)
  simpa only [F,G,Function.comp_def,one_mul] using (hA.comp tendsto_fst).mul hEval

/-- The raw Brownian reference at matching width converges in the
physical two-terminal O’Connell–Yor coordinates. -/
theorem tendstoInDistribution_oyMatchedWidthTropical_pair {N k : ℕ → ℕ} {T : ℕ → ℝ}
    (hN : ∀ n, 0 < N n) (hk : Tendsto k atTop atTop) (hT : ∀ n, 0 < T n)
    (hWidth : Tendsto (fun n ↦ oyTropicalMatchingWidthRatio (N n) (k n) (T n)) atTop (𝓝 1))
    (y : Fin 2 → ℝ)
    (hy : ∀ᶠ n in atTop, ∀ i, 0 ≤ T n+landscapeSHESpatialScale (T n)*y i/sqrt (N n:ℝ)) :
    TendstoInDistribution (fun n p i ↦ oySameClockTropicalCentered (N n) (k n) (T n) (y i) p) atTop
      (fun f i ↦ f 0 (y i)) (fun _ ↦ brownianMelonDriverLaw) parabolicAiryRankedPathLaw := by
  have mP (n : ℕ) : Measurable (fun p i ↦ oySameClockTropicalCentered (N n) (k n) (T n) (y i) p) := by
    apply Measurable.of_eval
    intro i
    unfold oySameClockTropicalCentered
    exact (((measurable_brownianMelonDriverLastPassage _ _ _).const_mul _).div_const _).sub_const _
  have mQ : Measurable (fun (f : ℕ → C(ℝ,ℝ)) i ↦ f 0 (y i)) := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (y i)).comp (measurable_pi_apply (0:ℕ))
  refine ⟨fun n ↦ (mP n).aemeasurable,mQ.aemeasurable,?_⟩
  let Q (n : ℕ) : ProbabilityMeasure (Fin 2 → ℝ) :=
    ⟨brownianMelonDriverLaw.map (fun p i ↦ oySameClockTropicalCentered (N n) (k n) (T n) (y i) p),
      (Measure.isProbabilityMeasure_map_iff (mP n).aemeasurable).mpr inferInstance⟩
  have h := tendsto_oyMatchedWidthTropical_pair hN hk hT hWidth y
  have h' : Tendsto Q atTop (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (fun f i ↦ f 0 (y i)))) := by
    apply h.congr'
    filter_upwards [hy] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    exact (map_oySameClockTropicalCentered_pair (N n) (k n) (hT n) y hn).symm
  convert h' using 2
  · apply ProbabilityMeasure.toMeasure_injective
    rfl
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure,Measure.coe_toProbabilityMeasure]

end HalfSpaceKPZ.Polymer
