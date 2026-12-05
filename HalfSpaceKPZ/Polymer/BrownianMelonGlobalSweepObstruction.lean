module

public import HalfSpaceKPZ.Polymer.BrownianMelonBottomFrontierScaling
import HalfSpaceKPZ.Polymer.BrownianMelonEdgeDiameter
import HalfSpaceKPZ.Polymer.BrownianMelonSweepRecordObstruction

/-! # The full-interval transformed-gap criterion fails at growing cutoffs -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- With a fixed positive source in the Airy scaling, the probability of
a global transformed-gap chain is small at sufficiently negative cutoff
and sufficiently large depth. -/
theorem eventually_measure_brownianMelonGlobalSweepGapChain_le
    {x : ℝ} (hx : 0 < x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c₀ > (0:ℝ), ∀ c ≥ c₀, ∀ᶠ d : ℕ in atTop,
      brownianMelonDriverLaw {w | ∃ X : ℕ → ℝ, Monotone X ∧
        2*((d:ℝ)+1)^(2/3:ℝ)*x ≤ X 0 ∧ X d ≤ standardBrownianEdgeTime d (-c) ∧
          brownianMelonSweepGapEvidence d d ((d:ℝ)+1) X w} ≤ ε := by
  obtain ⟨C,K,hC,hK,hBound⟩ := exists_measure_brownianMelonSweepGapChain_le_retention
  let η := ε/2/2
  have hη : 0 < η := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  have hQ : Tendsto (fun q : ℕ ↦ ENNReal.ofReal (C*exp (-(q:ℝ)))) atTop (𝓝 0) := by
    have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    change Tendsto (ENNReal.ofReal ∘ fun q : ℕ ↦ C*exp (-(q:ℝ))) atTop (𝓝 0)
    simpa only [Function.comp_apply,mul_zero,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (C*0)).comp (h.const_mul C)
  obtain ⟨q,hq,hQ'⟩ := ((eventually_ge_atTop (1:ℕ)).and (ENNReal.tendsto_nhds_zero.mp hQ η hη)).exists
  have hCut : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (K/(x*√(2*c)))) atTop (𝓝 0) := by
    have h := tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    have h' : Tendsto (fun c : ℝ ↦ K/(x*√(2*c))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (h.const_mul_atTop hx)
    change Tendsto (ENNReal.ofReal ∘ fun c : ℝ ↦ K/(x*√(2*c))) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h'
  obtain ⟨c₀,hc₀⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hCut η hη)
  refine ⟨max 1 c₀,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro c hc
  have hcPos : 0 < c := zero_lt_one.trans_le ((le_max_left _ _).trans hc)
  have hCut' := hc₀ c ((le_max_right _ _).trans hc)
  let N (d : ℕ) : ℝ := (d:ℝ)+1
  let B (d : ℕ) := standardBrownianEdgeTime d (-c)
  let A (d : ℕ) := x*(N d)^(2/3:ℝ)
  let U (d : ℕ) := 2*(N d)^(2/3:ℝ)*x
  have hN (d : ℕ) : 0 < N d := by unfold N; positivity
  have hNtop : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hScale : Tendsto (fun d ↦ (A d/2)/√(N d)) atTop atTop := by
    have he (d : ℕ) : (A d/2)/√(N d) = (x/2)*(N d)^(1/6:ℝ) := by
      unfold A
      rw [show x*(N d)^(2/3:ℝ)/2 = (x/2)*(N d)^(2/3:ℝ) by ring, mul_div_assoc,
        sqrt_eq_rpow,← rpow_sub (hN d)]
      congr 2
      norm_num
    rw [show (fun d ↦ (A d/2)/√(N d)) = (fun d ↦ (x/2)*(N d)^(1/6:ℝ)) from funext he]
    exact ((tendsto_rpow_atTop (by norm_num)).comp hNtop).const_mul_atTop (by positivity)
  have hBottom := tendsto_measure_brownianMelonDriverBottomSweepFrontier_ge_zero q
    (k := id) (eventually_ge_atTop q) (Eventually.of_forall hN) hScale
  have hDef := tendsto_measure_brownianRawRectangle_retentionDeficit_le_zero hx
  filter_upwards [eventually_ge_atTop q,eventually_standardBrownianEdgeTime_pos (-c),
    ENNReal.tendsto_nhds_zero.mp hBottom η hη,ENNReal.tendsto_nhds_zero.mp hDef η hη] with d hd hB hBot hRetain
  let t : ℝ≥0 := (N d).toNNReal
  let s : ℝ≥0 := (B d).toNNReal
  have hT : (t:ℝ) = N d := Real.coe_toNNReal _ (hN d).le
  have hS : (s:ℝ) = B d := Real.coe_toNNReal _ hB.le
  have hs : 0 < s := Real.toNNReal_pos.mpr hB
  have hdiff : (t:ℝ)-(s:ℝ) = (N d)^(2/3:ℝ)*(2*c) := by
    rw [hT,hS]
    unfold B N standardBrownianEdgeTime
    ring
  have hst : s < t := NNReal.coe_lt_coe.mp (sub_pos.mp (by rw [hdiff]; positivity))
  have hA : 0 < A d := by unfold A; positivity
  have hU : 0 ≤ U d := by unfold U; positivity
  have hCharge : K*(t:ℝ)/(A d*√((t:ℝ)-(s:ℝ))) = K/(x*√(2*c)) := by
    rw [hdiff,hT,sqrt_mul (Real.rpow_nonneg (hN d).le _),sqrt_eq_rpow,
      ← rpow_mul (hN d).le,show (2/3:ℝ)*(1/2) = 1/3 by norm_num]
    unfold A
    rw [mul_assoc,← mul_assoc ((N d)^(2/3:ℝ)),← rpow_add (hN d),
      show (2/3:ℝ)+1/3 = 1 by norm_num,rpow_one]
    field_simp [(hN d).ne']
  have hRetain' : brownianMelonDriverLaw {w | brownianMelonDriverRawRetentionDeficit d d (U d) (t:ℝ) w ≤ A d} ≤ η := by
    rw [hT]
    have he : {w | brownianMelonDriverRawRetentionDeficit d d (U d) (N d) w ≤ A d} =
        {w | lineEnsembleLastPassage (brownianMelonDriverLines w) 0 d 0 (N d) ≤
          (w d (U d).toNNReal-w d 0)+lineEnsembleLastPassage (brownianMelonDriverLines w) 0 d (U d) (N d)+A d} := by
      ext w
      simp only [mem_ofPred_eq,brownianMelonDriverRawRetentionDeficit,Nat.sub_self]
      constructor <;> intro hh <;> linarith only [hh]
    rw [he]
    exact hRetain
  have hBot' : brownianMelonDriverLaw {w | A d/2 ≤ brownianMelonDriverBottomSweepFrontier d q (t:ℝ) w} ≤ η := by
    rw [hT]
    exact hBot
  have hD := hBound hq (le_refl d) hd hs hst hU hA
  rw [hCharge,hT,hS] at hD
  rw [hT] at hRetain' hBot'
  have h := hD.trans (add_le_add (add_le_add (add_le_add hRetain' hBot') hQ') hCut')
  exact h.trans_eq (by rw [show η+η+η+η = (η+η)+(η+η) by ac_rfl]; simp [η,ENNReal.add_halves])

end HalfSpaceKPZ.Polymer
