module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaPathLimit
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaOdd
public import HalfSpaceKPZ.Polymer.GammaRowBrownian
import HalfSpaceKPZ.Polymer.ArrayApproximation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Functional limit of the parity-centered free log-gamma walk -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Spatial mesh. The finite-row extension is inactive for `N ≥ 1`. -/
@[expose] def freeLogGammaMesh (N : ℕ) : ℝ := (max 1 (√(N:ℝ)))⁻¹

/-- Alternating orientation, with `true` meaning even-to-odd at the first edge. -/
@[expose] def freeLogGammaOrientation (initial : Bool) (i : ℕ) : Bool :=
  if i%2=0 then initial else !initial

@[expose] def freeLogGammaSign (initial : Bool) (i : ℕ) : ℝ :=
  if freeLogGammaOrientation initial i then 1 else -1

private theorem freeLogGammaSign_succ (initial : Bool) (i : ℕ) :
    freeLogGammaSign initial (i+1) = -freeLogGammaSign initial i := by
  by_cases h : i%2=0
  · have h' : (i+1)%2 ≠ 0 := by omega
    cases initial <;> norm_num [freeLogGammaSign,freeLogGammaOrientation,h,h']
  · have h' : (i+1)%2 = 0 := by omega
    cases initial <;> norm_num [freeLogGammaSign,freeLogGammaOrientation,h,h']

private theorem sq_freeLogGammaSign (initial : Bool) (i : ℕ) : freeLogGammaSign initial i^2=1 := by
  unfold freeLogGammaSign
  split <;> norm_num

private theorem abs_sum_freeLogGammaSign (initial : Bool) (m : ℕ) :
    |∑ i ∈ range m, freeLogGammaSign initial i| ≤ 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [freeLogGammaSign]; split <;> norm_num
  | more m hm _ =>
    rw [sum_range_succ,sum_range_succ,freeLogGammaSign_succ,add_neg_cancel_right]
    exact hm

/-- Realized parity-centered increments in the actual gamma row. In particular,
subtracting `log θ` from the raw odd sites gives `log (G/θ)` on even-to-odd
steps and its negative on odd-to-even steps, with `G = W⁻¹`. -/
@[expose] def freeLogGammaWalkStep (N : ℕ) (initial : Bool) (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  freeLogGammaSign initial i * log (ω i/(max 1 (√(N:ℝ)+1/2)))

theorem map_freeLogGammaWalkStep (N : ℕ) (initial : Bool) (i : ℕ) :
    (gammaRowLaw (1/2) N).map (freeLogGammaWalkStep N initial i) =
      centeredFreeLogGammaStep (max 1 (√(N:ℝ)+1/2)) (freeLogGammaOrientation initial i) := by
  let d := max 1 (√(N:ℝ)+1/2)
  let f (x : ℝ) := freeLogGammaSign initial i*log (x/d)
  change (Measure.infinitePi (fun _ : ℕ => gammaMeasure d 1)).map (f ∘ (fun ω => ω i)) =
    (gammaMeasure d 1).map f
  have hf : Measurable f := (measurable_id.div_const _).log.const_mul _
  rw [← Measure.map_map hf (measurable_pi_apply i)]
  have inst : IsProbabilityMeasure (gammaMeasure (max 1 (√(N:ℝ)+1/2)) 1) :=
    isProbabilityMeasure_gammaMeasure (zero_lt_one.trans_le (le_max_left _ _)) one_pos
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => gammaMeasure (max 1 (√(N:ℝ)+1/2)) 1) i).map_eq]

/-- The actual parity-centered free increments, polygonally interpolated at
mesh `1/√N`, converge on each compact interval to unit-variance Brownian motion.
The initial parity may vary deterministically with the row. -/
theorem tendstoInDistribution_freeLogGammaWalk_brownian
    (initial : ℕ → Bool) (n : ℕ → ℕ) (L : ℝ≥0)
    (hL : ∀ N, (L:ℝ) ≤ freeLogGammaMesh N*n N) :
    TendstoInDistribution (fun N ω => scaledUnitFreePath L
      (polygonalFreeWalk (freeLogGammaWalkStep N (initial N)) (n N) (freeLogGammaMesh N) 0 ω))
      atTop (scaledUnitBrownianPath L) (gammaRowLaw (1/2)) brownianPathLaw := by
  let s (N : ℕ) := max 1 (√(N:ℝ))
  let δ := freeLogGammaMesh
  have hs₀ (N : ℕ) : 0 < s N := zero_lt_one.trans_le (le_max_left _ _)
  have hδ (N : ℕ) : 0 < δ N := inv_pos.mpr (hs₀ N)
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono (fun N => le_max_right _ _) (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK⟩ := eventually_atTop.1 eventually_standardizedGammaRelativeLog_moments
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (tendsto_gamma_log_relative_variance.eventually_lt_const (show (1:ℝ)<2 by norm_num))
  let a (N : ℕ) := max (max (max K J) 8) (√(N:ℝ)+1/2)
  have ha₈ (N : ℕ) : 8 ≤ a N := (le_max_right _ _).trans (le_max_left _ _)
  have ha₀ (N : ℕ) : 0 < a N := (by norm_num : (0:ℝ) < 8).trans_le (ha₈ N)
  have hsa (N : ℕ) : s N ≤ a N := max_le ((by norm_num : (1:ℝ) ≤ 8).trans (ha₈ N))
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/2)).trans (le_max_right _ _))
  have hsqrt : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun N : ℕ => √(N:ℝ)+1/2) atTop atTop := tendsto_atTop_add_const_right _ _ hsqrt
  have ha' : a =ᶠ[atTop] (fun N => √(N:ℝ)+1/2) :=
    (hh.eventually_ge_atTop _).mono (fun _ h => max_eq_right h)
  have hs' : s =ᶠ[atTop] (fun N => √(N:ℝ)) :=
    (hsqrt.eventually_ge_atTop 1).mono (fun _ h => max_eq_right h)
  have ha : Tendsto a atTop atTop := hh.congr' ha'.symm
  have hr : Tendsto (fun N => s N/a N) atTop (𝓝 1) := by
    apply ((tendsto_pos_div_offset_atTop (1/2)).comp hsqrt).congr'
    filter_upwards [ha',hs'] with N hN hS
    change √(N:ℝ)/(√(N:ℝ)+1/2) = s N/a N
    rw [hN,hS]
  let ν (N : ℕ) := gammaMeasure (a N) 1
  let μ (N : ℕ) := Measure.infinitePi (fun _ : ℕ => ν N)
  let (N : ℕ) : IsProbabilityMeasure (ν N) := isProbabilityMeasure_gammaMeasure (ha₀ N) one_pos
  let (N : ℕ) : IsProbabilityMeasure (μ N) := by unfold μ; infer_instance
  let f (N : ℕ) (x : ℝ) := log (x/a N)
  let V (N : ℕ) := variance (f N) (ν N)
  let b (N : ℕ) := √(V N)
  let σ (N i : ℕ) := freeLogGammaSign (initial N) i
  let X (N i : ℕ) (ω : ℕ → ℝ) := σ N i * standardizedGammaRelativeLog (a N) (ω i)
  let Y (N i : ℕ) (ω : ℕ → ℝ) := σ N i * f N (ω i)
  have mX' (N i : ℕ) : Measurable (fun x => σ N i * standardizedGammaRelativeLog (a N) x) := by
    unfold standardizedGammaRelativeLog
    exact (((measurable_id.div_const _).log.sub_const _).div_const _).const_mul _
  have mX (N i : ℕ) : Measurable (X N i) := (mX' N i).comp (measurable_pi_apply i)
  have mY (N i : ℕ) : Measurable (Y N i) := ((measurable_pi_apply i).div_const _).log.const_mul _
  have hX (N : ℕ) : iIndepFun (X N) (μ N) := iIndepFun_infinitePi (mX' N)
  have hσ₂ (N i : ℕ) : σ N i^2 = 1 := sq_freeLogGammaSign _ _
  have hσ₄ (N i : ℕ) : σ N i^4 = 1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hσ₂,one_pow]
  have hM (N i : ℕ) : MemLp (X N i) 4 (μ N) ∧
      (∫ ω, X N i ω ^4 ∂μ N) ≤ 6500 ∧ (∫ ω, X N i ω ∂μ N) = 0 ∧
      (∫ ω, X N i ω^2 ∂μ N) = 1 := by
    let e (ω : ℕ → ℝ) := ω i
    let Z (ω : ℕ → ℝ) := standardizedGammaRelativeLog (a N) (e ω)
    have mZ₀ : Measurable (standardizedGammaRelativeLog (a N)) := by
      unfold standardizedGammaRelativeLog
      exact ((measurable_id.div_const _).log.sub_const _).div_const _
    have he : MeasurePreserving e (μ N) (ν N) := measurePreserving_eval_infinitePi _ i
    have hI (g : ℝ → ℝ) (hg : Measurable g) : (∫ ω, g (e ω) ∂μ N) = ∫ x, g x ∂ν N := by
      rw [← he.map_eq,integral_map he.measurable.aemeasurable hg.aestronglyMeasurable]
    have h := hK (a N) ((le_max_left K J).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hZ₄ : Integrable (fun ω => Z ω^4) (μ N) := he.integrable_comp_of_integrable h.1
    have hZL : MemLp Z 4 (μ N) := by
      apply (integrable_norm_rpow_iff (mZ₀.comp he.measurable).aestronglyMeasurable (by norm_num) (by norm_num)).1
      change Integrable (fun ω => ‖Z ω‖ ^ (4:ℝ)) (μ N)
      apply hZ₄.congr (Eventually.of_forall fun ω => ?_)
      change Z ω^4 = ‖Z ω‖ ^ (4:ℝ)
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs]
      simp only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]
    refine ⟨hZL.const_mul _,?_,?_,?_⟩
    · simp_rw [X,mul_pow,hσ₄,one_mul]
      exact (hI _ (mZ₀.pow_const 4)).le.trans h.2.1
    · rw [show (∫ ω, X N i ω ∂μ N) = σ N i*(∫ ω, Z ω ∂μ N) from integral_const_mul _ _]
      rw [show (∫ ω, Z ω ∂μ N) = 0 from (hI _ mZ₀).trans h.2.2.1,mul_zero]
    · simp_rw [X,mul_pow,hσ₂,one_mul]
      exact (hI _ (mZ₀.pow_const 2)).trans h.2.2.2
  have hAV : Tendsto (fun N => a N*V N) atTop (𝓝 1) := tendsto_gamma_log_relative_variance.comp ha
  have hV₀ (N : ℕ) : 0 ≤ V N := variance_nonneg _ _
  have hV : Tendsto V atTop (𝓝 0) := by
    have h := hAV.mul (tendsto_inv_atTop_zero.comp ha)
    rw [one_mul] at h
    apply h.congr'
    exact Eventually.of_forall fun N => by dsimp; field_simp [(ha₀ N).ne']
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [Function.comp_def,sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hV
  have hbB (N : ℕ) : b N^2 ≤ 2*δ N := by
    have h : a N*V N ≤ 2 := (hJ (a N) ((le_max_right K J).trans ((le_max_left _ _).trans (le_max_left _ _)))).le
    change (sqrt (V N))^2 ≤ 2*(s N)⁻¹
    rw [sq_sqrt (hV₀ N),← div_eq_mul_inv,le_div_iff₀ (hs₀ N)]
    exact (mul_le_mul_of_nonneg_left (hsa N) (hV₀ N)).trans (by simpa only [mul_comm] using h)
  have hFloor (u : ℝ≥0) : Tendsto (fun N => b N^2*(⌊(u:ℝ)/δ N⌋₊:ℝ)) atTop (𝓝 (u:ℝ)) := by
    have h := (hAV.mul hr).mul ((tendsto_nat_floor_mul_div_atTop u.property).comp hs)
    simp only [one_mul] at h
    apply h.congr'
    exact Eventually.of_forall fun N => by
      change (a N*V N)*(s N/a N)*((⌊(u:ℝ)*s N⌋₊:ℝ)/s N) = (sqrt (V N))^2*(⌊(u:ℝ)/(s N)⁻¹⌋₊:ℝ)
      rw [div_inv_eq_mul,sq_sqrt (hV₀ N)]
      field_simp [(ha₀ N).ne',(hs₀ N).ne']
  have hCenter := tendstoInDistribution_scaledUnitFreePath_brownian X b δ n L hδ hL hX mX
    (fun N i => (hM N i).1) (fun N i => (hM N i).2.2.1) (fun N i => (hM N i).2.2.2)
    (by norm_num) (fun N i => (hM N i).2.1) (by norm_num) hbB hb hFloor
  let P (N : ℕ) := scaledUnitFreePath L ∘ polygonalFreeWalk (fun i ω => b N*X N i ω) (n N) (δ N) 0
  let Q (N : ℕ) := scaledUnitFreePath L ∘ polygonalFreeWalk (Y N) (n N) (δ N) 0
  have mP (N : ℕ) : Measurable (P N) := (ContinuousMap.continuous_precomp _).measurable.comp
    (measurable_polygonalFreeWalk _ (fun i => (mX N i).const_mul _) _ _ _)
  have mQ (N : ℕ) : Measurable (Q N) := (ContinuousMap.continuous_precomp _).measurable.comp
    (measurable_polygonalFreeWalk _ (mY N) _ _ _)
  let d (N : ℕ) := ∫ x, f N x ∂ν N
  have hd : Tendsto d atTop (𝓝 0) := by
    have hh := (tendsto_gamma_log_relative_mean.comp ha).mul (tendsto_inv_atTop_zero.comp ha)
    rw [mul_zero] at hh
    apply hh.congr'
    exact Eventually.of_forall fun N => by dsimp [d,f,ν]; field_simp [(ha₀ N).ne']
  have hDist : ∀ᶠ N in atTop, ∀ ω, dist (P N ω) (Q N ω) ≤ 2*|d N| := by
    filter_upwards [hAV.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with N hN ω
    have hVpos : 0 < V N := pos_of_mul_pos_right hN (ha₀ N).le
    have hb₀ : b N ≠ 0 := (sqrt_pos.2 hVpos).ne'
    have hStep (i : ℕ) : b N*X N i ω = Y N i ω-σ N i*d N := by
      change b N*(σ N i*((f N (ω i)-d N)/b N)) = _
      dsimp [Y]
      field_simp
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le (P N ω-Q N ω) (show 0 ≤ 2*|d N| by positivity)).2
    intro u
    let t := (L:ℝ)*u.val
    have ht₀ : 0 ≤ t := mul_nonneg L.property u.property.1
    have ht : t ≤ δ N*n N := (mul_le_of_le_one_right L.property u.property.2).trans (hL N)
    let m := ⌊t/δ N⌋₊
    let c := t/δ N-(m:ℝ)
    have hc₀ : 0 ≤ c := sub_nonneg.mpr (Nat.floor_le (div_nonneg ht₀ (hδ N).le))
    have hc₁ : c ≤ 1 := by dsimp [c,m]; linarith [Nat.lt_floor_add_one (t/δ N)]
    have hP := polygonalFreeWalk_apply_floor (fun i ω => b N*X N i ω) (n N) (hδ N) 0 ω ht₀ ht
    have hQ := polygonalFreeWalk_apply_floor (Y N) (n N) (hδ N) 0 ω ht₀ ht
    dsimp only at hP hQ
    change |polygonalFreeWalk (fun i ω => b N*X N i ω) (n N) (δ N) 0 ω t-
      polygonalFreeWalk (Y N) (n N) (δ N) 0 ω t| ≤ _
    calc
      _ = |(∑ i ∈ range m, σ N i)*d N+c*(σ N m*d N)| := by
        have hEq := congrArg₂ (fun x y : ℝ => |x-y|) hP hQ
        refine hEq.trans ?_
        change |(0+(∑ i ∈ range m, b N*X N i ω)+c*(b N*X N m ω))-
          (0+(∑ i ∈ range m, Y N i ω)+c*Y N m ω)| = _
        simp_rw [hStep,sum_sub_distrib,← sum_mul]
        rw [← abs_neg ((∑ i ∈ range m, σ N i)*d N+c*(σ N m*d N))]
        congr 1
        ring
      _ ≤ |(∑ i ∈ range m, σ N i)*d N|+|c*(σ N m*d N)| := abs_add_le _ _
      _ ≤ 2*|d N| := by
        have hS : |σ N m| = 1 := by unfold σ freeLogGammaSign; split <;> norm_num
        rw [abs_mul,abs_mul,abs_mul,hS,one_mul,abs_of_nonneg hc₀,two_mul]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_sum_freeLogGammaSign _ _))
          (mul_le_of_le_one_left (abs_nonneg _) hc₁)
  have hQ : TendstoInDistribution Q atTop (scaledUnitBrownianPath L) μ brownianPathLaw := by
    apply tendstoInDistribution_of_coupled_dist (X := P) hCenter mP mQ
    intro ε hε
    have hε' : ∀ᶠ N in atTop, 2*|d N| < ε := by
      have hz : Tendsto (fun N => 2*|d N|) atTop (𝓝 0) := by simpa using hd.abs.const_mul 2
      exact hz.eventually_lt_const hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hDist,hε'] with N hN hsmall
    rw [show {ω | ε ≤ dist (P N ω) (Q N ω)} = ∅ by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun ω hω => (not_lt_of_ge hω) ((hN ω).trans_lt hsmall), measureReal_empty]
  let R (N : ℕ) := scaledUnitFreePath L ∘ polygonalFreeWalk (freeLogGammaWalkStep N (initial N)) (n N) (δ N) 0
  have mR (N : ℕ) : Measurable (R N) := (ContinuousMap.continuous_precomp _).measurable.comp
    (measurable_polygonalFreeWalk _ (fun i => by unfold freeLogGammaWalkStep; fun_prop) _ _ _)
  refine ⟨fun N => (mR N).aemeasurable,hQ.aemeasurable_limit,hQ.tendsto.congr' ?_⟩
  filter_upwards [ha',hh.eventually_ge_atTop 1] with N hN h₁
  apply (Measure.toProbabilityMeasure_inj _ _).mpr
  unfold μ ν gammaRowLaw Q Y f freeLogGammaWalkStep
  rw [hN,max_eq_right h₁]
  rfl

end HalfSpaceKPZ.Polymer
