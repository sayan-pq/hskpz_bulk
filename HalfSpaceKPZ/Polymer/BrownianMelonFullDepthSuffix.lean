module

public import HalfSpaceKPZ.Polymer.BrownianMelonRectanglePath
public import HalfSpaceKPZ.Polymer.OConnellYorTropicalComparisonScale

/-! # Growth of an unconstrained full-depth suffix in the Airy edge chart -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 350000

namespace HalfSpaceKPZ.Polymer

/-- Exact affine image of the edge top marginal for an unconstrained
full-depth suffix starting at a fixed negative normalized endpoint. -/
theorem map_standardBrownianMelon_suffix_eq_origin (k : ℕ) {a : ℝ} (ha : a < 0)
    (hq : 0 ≤ (k:ℝ)+1+2*((k:ℝ)+1)^(2/3:ℝ)*a) :
    let N : ℝ := k+1
    let τ := 2*N^(2/3:ℝ)
    let v := sqrt ((-τ*a)/N)
    let μ := (standardAiryEdgeBrownianMelonLaw k).toMeasure
    μ.map (fun f ↦ lineEnsembleLastPassage f 0 k a 0) =
      μ.map (fun f ↦ v*(f 0 0+2*N^(2/3:ℝ)) - 2*N^(1/3:ℝ)*(-a)) := by
  intro N τ v μ
  let b := -2*N^(1/3:ℝ)
  let c := -2*N^(2/3:ℝ)
  let L (p : ℕ → C(ℝ≥0,ℝ)) (s t : ℝ) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k s t
  let q : ℝ≥0 := (N+τ*a).toNNReal
  have hN : 0 < N := by dsimp [N]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hDim : (q:ℝ) = N+τ*a := Real.coe_toNNReal _ hq
  have hqN : (q:ℝ) ≤ N := by rw [hDim]; linarith only [mul_neg_of_pos_of_neg hτ ha]
  have hT : 0 < -τ*a := mul_pos_of_neg_of_neg (neg_neg_of_pos hτ) ha
  have hs : ((q:ℝ)-N)/τ = a := by rw [hDim,add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  let P := brownianMelonRescaledPaths k N τ (N^(-(1/3):ℝ)) b c
  let G (z : ℝ) := N^(-(1/3):ℝ)*z+b*(-a)
  have mP : Measurable P := measurable_brownianMelonRescaledPaths ..
  have mL (s t : ℝ) : Measurable (fun p ↦ L p s t) := measurable_brownianMelonDriverLastPassage .. 
  have mG : Measurable G := by unfold G; fun_prop
  have hL : (fun f ↦ lineEnsembleLastPassage f 0 k a 0) ∘ P = G ∘ (fun p ↦ L p q N) := by
    funext p
    have h := brownianMelonRescaledPaths_fullDepth p k N τ (N^(-(1/3):ℝ)) b c q 0 hτ
      (rpow_nonneg hN.le _) q.coe_nonneg (by simpa only [mul_zero, add_zero] using hqN)
    dsimp only at h
    rw [hs] at h
    simpa only [P,G,L,Function.comp_apply,mul_zero,add_zero,zero_sub] using h
  have mp : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ (f,(a,(0:ℝ)))) :=
    measurable_id.prodMk measurable_const
  have mRead : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ lineEnsembleLastPassage f 0 k a 0) :=
    (continuous_lineEnsembleLastPassage 0 k).measurable.comp mp
  have mEval : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f 0 0) :=
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  have mTop : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ v*(f 0 0+2*N^(2/3:ℝ)) - 2*N^(1/3:ℝ)*(-a)) :=
    ((mEval.add_const _).const_mul _).sub_const _
  have hShift : brownianMelonDriverLaw.map (fun p ↦ L p q N) =
      brownianMelonDriverLaw.map (fun p ↦ L p 0 (-τ*a)) := by
    have h := map_brownianMelonDriverLastPassage_eq_of_shift k q hqN
    rw [show N-(q:ℝ) = -τ*a by rw [hDim]; ring] at h
    exact h
  have hScale : brownianMelonDriverLaw.map (fun p ↦ L p 0 (-τ*a)) =
      brownianMelonDriverLaw.map (fun p ↦ v*L p 0 N) :=
    map_brownianMelonLastPassage_duration_scale k hT hN
  change (brownianMelonDriverLaw.map P).map _ = (brownianMelonDriverLaw.map P).map _
  rw [Measure.map_map mRead mP,hL,← Measure.map_map mG (mL q N), hShift,hScale,
    Measure.map_map mG ((mL 0 N).const_mul _), Measure.map_map mTop mP]
  apply Measure.map_congr
  filter_upwards [ae_brownianMelonRescaledPaths_top k N τ (N^(-(1/3):ℝ)) b c 0
    (by simpa only [mul_zero, add_zero] using hN.le)] with p hp
  have hP : P p 0 0 = N^(-(1/3):ℝ)*L p 0 N-2*N^(2/3:ℝ) := by
    simpa only [P,L,c,mul_zero,add_zero,sub_eq_add_neg,neg_mul] using hp
  change G (v*L p 0 N) = v*(P p 0 0+2*N^(2/3:ℝ))-2*N^(1/3:ℝ)*(-a)
  rw [hP]
  unfold G b
  ring

/-- The unconstrained full-depth suffix at a fixed negative point diverges
to positive infinity in probability. Thus a bound by this suffix alone
cannot localize an optimizer's crossing time at growing rank. -/
theorem eventually_measure_standardBrownianMelon_suffix_le {a : ℝ} (ha : a < 0)
    (M : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (standardAiryEdgeBrownianMelonLaw k).toMeasure
      {f | lineEnsembleLastPassage f 0 k a 0 ≤ M} ≤ ε := by
  obtain ⟨B,hB,hTop⟩ := exists_eventually_measure_restoredTop_abs_tail_le
    tendsto_standardAiryEdgeBrownianMelonLaw ε hε
  let C := sqrt (2*(-a))
  have hC : 0 < C := sqrt_pos.mpr (by linarith)
  let N (k : ℕ) : ℝ := (k:ℝ)+1
  have hN (k : ℕ) : 0 < N k := by dsimp [N]; positivity
  have hNa (k : ℕ) : 1 ≤ N k := by dsimp [N]; linarith [show 0 ≤ (k:ℝ) from Nat.cast_nonneg k]
  have hn : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k ↦ (N k)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp hn
  have hLarge : ∀ᶠ k in atTop, (max (0:ℝ) (M+B*C)+1+2*(-a))/(2*C) ≤ (N k)^(1/6:ℝ) :=
    hs.eventually_ge_atTop _
  have hq : ∀ᶠ k in atTop, standardAiryEdgeBrownianSource 0 k ≤ a :=
    (tendsto_standardAiryEdgeBrownianSource 0).eventually_le_atBot _
  filter_upwards [hLarge,hq,hTop 0] with k hk hqk ht
  let τ := 2*(N k)^(2/3:ℝ)
  have hτ : 0 < τ := by dsimp [τ]; positivity [hN k]
  have hQ : 0 ≤ N k+τ*a := by
    have h := (div_le_iff₀ hτ).mp (show -(N k)/τ ≤ a by
      simpa only [standardAiryEdgeBrownianSource,zero_sub,neg_div] using hqk)
    linarith only [h]
  let v := sqrt ((-τ*a)/(N k))
  have hv : v = C*(N k)^(-(1/6):ℝ) := by
    have hsqrt : ((-τ*a)/(N k)) = (2*(-a)) * (N k)^(-(1/3):ℝ) := by
      have hPower : (N k)^(2/3:ℝ) = (N k)^(-(1/3):ℝ) * N k := by
        calc
          _ = (N k)^(-(1/3):ℝ) * (N k)^(1:ℝ) := by rw [← rpow_add (hN k)]; norm_num
          _ = _ := by rw [rpow_one]
      dsimp [τ]
      rw [hPower]
      field_simp [(hN k).ne']
    unfold v C
    rw [hsqrt,sqrt_mul (by linarith : 0 ≤ 2*(-a)),
      sqrt_eq_rpow ((N k)^(-(1/3):ℝ)),← rpow_mul (hN k).le]
    norm_num
  have hv0 : 0 < v := by rw [hv]; exact mul_pos hC (rpow_pos_of_pos (hN k) _)
  have hvC : v ≤ C := by
    rw [hv]
    exact mul_le_of_le_one_right hC.le (rpow_le_one_of_one_le_of_nonpos (hNa k) (by norm_num))
  have hv2 : v*(2*(N k)^(2/3:ℝ)) =
      (N k)^(1/3:ℝ)*(2*C*(N k)^(1/6:ℝ)) := by
    rw [hv]
    calc
      _ = 2*C*((N k)^(-(1/6):ℝ)*(N k)^(2/3:ℝ)) := by ring
      _ = 2*C*((N k)^(1/3:ℝ)*(N k)^(1/6:ℝ)) := by rw [← rpow_add (hN k),← rpow_add (hN k)]; norm_num
      _ = _ := by ring
  have hLower : M < v*(-B+2*(N k)^(2/3:ℝ))-2*(N k)^(1/3:ℝ)*(-a) := by
    have h1 := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hk
    have h2 : max 0 (M+B*C)+1 ≤ 2*C*(N k)^(1/6:ℝ)-2*(-a) := by
      linarith only [h1]
    have h3 : 1 ≤ (N k)^(1/3:ℝ) := one_le_rpow (hNa k) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2*C*(N k)^(1/6:ℝ)-2*(-a) by
      linarith [le_max_left (0:ℝ) (M+B*C)])
    have h5 := mul_le_mul_of_nonneg_right hvC hB
    rw [mul_add,hv2]
    linarith only [h2,h4,h5,le_max_right (0:ℝ) (M+B*C)]
  let μ := (standardAiryEdgeBrownianMelonLaw k).toMeasure
  let F (f : ℕ → C(ℝ,ℝ)) := lineEnsembleLastPassage f 0 k a 0
  let G (f : ℕ → C(ℝ,ℝ)) := v*(f 0 0+2*(N k)^(2/3:ℝ))-2*(N k)^(1/3:ℝ)*(-a)
  have mp : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ (f,(a,(0:ℝ)))) :=
    measurable_id.prodMk measurable_const
  have mF : Measurable F := (continuous_lineEnsembleLastPassage 0 k).measurable.comp mp
  have mEval : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f 0 0) :=
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  have mG : Measurable G := ((mEval.add_const _).const_mul _).sub_const _
  change μ (F ⁻¹' Iic M) ≤ ε
  rw [← Measure.map_apply mF measurableSet_Iic,map_standardBrownianMelon_suffix_eq_origin k ha hQ,
    show _ = μ.map G from rfl,Measure.map_apply mG measurableSet_Iic]
  refine (measure_mono (show G ⁻¹' Iic M ⊆ {f | B ≤ |f 0 0+(0:ℝ)^2|} from ?_)).trans ht
  intro f hf
  change G f ≤ M at hf
  change B ≤ |f 0 0+(0:ℝ)^2|
  by_contra! h
  have hVal : -B < f 0 0 := by simpa using (neg_lt_of_abs_lt h)
  have hh := mul_lt_mul_of_pos_left (add_lt_add_left hVal (2*(N k)^(2/3:ℝ))) hv0
  change v*(f 0 0+2*(N k)^(2/3:ℝ))-2*(N k)^(1/3:ℝ)*(-a) ≤ M at hf
  linarith only [hLower,hh,hf]

end HalfSpaceKPZ.Polymer
