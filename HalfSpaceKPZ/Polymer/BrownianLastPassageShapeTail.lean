module

public import HalfSpaceKPZ.Polymer.BrownianLastPassageGrid
public import HalfSpaceKPZ.Polymer.BrownianMelonEdgeDiameter
public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
public import HalfSpaceKPZ.Polymer.OConnellYorTropicalComparisonScale
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.PSeries

/-! # Summable Brownian last-passage deviations at the scale of DOV Theorem 6.3 -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)
private abbrev Drivers := ℕ → C(ℝ≥0,ℝ)

private theorem ae_brownianMelonDriverLines_at_zero :
    ∀ᵐ p ∂brownianMelonDriverLaw, ∀ i, brownianMelonDriverLines p i 0 = 0 := by
  apply ae_all_iff.mpr
  intro i
  have h := (show MeasurePreserving (fun p : Drivers ↦ p i) brownianMelonDriverLaw
      brownianPathLaw from measurePreserving_eval_infinitePi _ i).quasiMeasurePreserving.ae
    isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  simpa only [brownianMelonDriverLines,ContinuousMap.coe_mk,Real.toNNReal_zero] using h

/-- The checked Brownian edge limit puts at least half of the probability in
a fixed-radius window about the Brownian shape at each sufficiently large rank. -/
theorem exists_eventually_brownianLastPassage_center_mass {x : ℝ} (hx : 0 < x) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (1/2:ℝ) ≤ brownianMelonDriverLaw
      {p | |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x -
        2*Real.sqrt x*Real.sqrt (((k+1:ℕ):ℝ))| < U} := by
  let E (r : ℝ) : Set Paths := {f | |f 0 0| < r}
  have hOpen (r : ℝ) : IsOpen (E r) :=
    isOpen_lt (((continuous_eval_const 0).comp (continuous_apply 0)).abs) continuous_const
  have hUniv : (⋃ n : ℕ, E n) = univ := by
    ext f
    simp only [mem_iUnion,mem_univ,iff_true,E,mem_ofPred_eq]
    exact exists_nat_gt |f 0 0|
  have hMass : Tendsto (fun n : ℕ ↦ parabolicAiryRankedPathLaw (E n)) atTop (𝓝 1) := by
    have hMono : Monotone (fun n : ℕ ↦ E n) :=
      fun a b hab f hf ↦ (show |f 0 0| < (a:ℝ) from hf).trans_le (by exact_mod_cast hab)
    have h := tendsto_measure_iUnion_atTop (μ := parabolicAiryRankedPathLaw) hMono
    change Tendsto (fun n : ℕ ↦ parabolicAiryRankedPathLaw (E n)) atTop
      (𝓝 (parabolicAiryRankedPathLaw (⋃ n : ℕ, E n))) at h
    rw [hUniv,measure_univ] at h
    exact h
  have hHalf : ENNReal.ofReal (1/2:ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  obtain ⟨n,hn,hnPos⟩ := ((hMass.eventually_const_lt hHalf).and (eventually_gt_atTop (0:ℕ))).exists
  have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    tendsto_standardAiryEdgeBrownianMelonLaw (hOpen n)
  have hLim' : parabolicAiryRankedPathLaw (E n) ≤
      liminf (fun k : ℕ ↦ (standardAiryEdgeBrownianMelonLaw k).toMeasure (E n)) atTop := by
    simpa only [Measure.coe_toProbabilityMeasure] using hLim
  refine ⟨Real.sqrt x*n,by positivity,?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (hn.trans_le hLim')] with k hk
  let N : ℝ := (k:ℝ)+1
  let L (s : ℝ) (p : Drivers) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 s
  let C : ℝ := 2*Real.sqrt x*Real.sqrt N
  let J : Set ℝ := {r | |r-C| < Real.sqrt x*n}
  have hJ : MeasurableSet J := (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet
  have hN : 0 < N := by dsimp [N]; positivity
  have hN₁ : 1 ≤ N := by dsimp [N]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  let z := Real.sqrt (x/N)
  have hz : 0 < z := Real.sqrt_pos.2 (div_pos hx hN)
  have hScaling : brownianMelonDriverLaw {p | L x p ∈ J} =
      brownianMelonDriverLaw {p | z*L N p ∈ J} := by
    change brownianMelonDriverLaw ((L x) ⁻¹' J) =
      brownianMelonDriverLaw ((fun p ↦ z*L N p) ⁻¹' J)
    rw [← Measure.map_apply (measurable_brownianMelonDriverLastPassage k 0 x) hJ,
      ← Measure.map_apply ((measurable_brownianMelonDriverLastPassage k 0 N).const_mul z) hJ]
    rw [map_brownianMelonLastPassage_duration_scale k hx hN]
  have hLaw : (standardAiryEdgeBrownianMelonLaw k).toMeasure =
      brownianMelonDriverLaw.map (standardAiryEdgeBrownianMelonPaths k) := rfl
  rw [hLaw,Measure.map_apply (measurable_standardAiryEdgeBrownianMelonPaths k) (hOpen n).measurableSet] at hk
  have hIncl : ∀ᵐ p ∂brownianMelonDriverLaw,
      p ∈ standardAiryEdgeBrownianMelonPaths k ⁻¹' E n → p ∈ {p | z*L N p ∈ J} := by
    filter_upwards [ae_brownianMelonDriverLines_at_zero] with p hp hpE
    have hTop := lineEnsembleTropicalMelon_top (brownianMelonDriverLines p) 0 k (a := 0) hN.le
    simp only [Nat.zero_add,hp k,add_zero] at hTop
    have he : standardAiryEdgeBrownianMelonPaths k p 0 0 = N^(-(1/3):ℝ)*(L N p-2*N) := by
      change N^(-(1/3):ℝ)*lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 k 0 0
        (N+2*N^(2/3:ℝ)*0) + (-2*N^(1/3:ℝ))*0 + (-2*N^(2/3:ℝ)) = _
      rw [mul_zero,mul_zero,add_zero,add_zero,hTop]
      have hPow : N^(-(1/3):ℝ)*N = N^(2/3:ℝ) := by
        calc
          _ = N^(-(1/3):ℝ)*N^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
      linear_combination 2*hPow
    have hCenter : z*(2*N) = C := by
      unfold z C
      rw [Real.sqrt_div hx.le N,show 2*Real.sqrt x*Real.sqrt N = Real.sqrt x*(2*Real.sqrt N) by ring]
      have hSq := Real.sq_sqrt hN.le
      have hS : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
      field_simp
      nlinarith only [hSq]
    have hScale : z ≤ Real.sqrt x * N^(-(1/3):ℝ) := by
      unfold z
      rw [Real.sqrt_div hx.le N,show Real.sqrt N = N^(1/2:ℝ) from Real.sqrt_eq_rpow N]
      rw [div_eq_mul_inv,← Real.rpow_neg hN.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num))
        (Real.sqrt_nonneg x)
    have hEdge : |N^(-(1/3):ℝ)*(L N p-2*N)| < (n:ℝ) := by
      rw [← he]
      exact hpE
    have hScaled : z*|L N p-2*N| < Real.sqrt x * (n:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hScale (abs_nonneg _)).trans_lt ?_
      rw [mul_assoc,← abs_of_nonneg (Real.rpow_nonneg hN.le (-(1/3):ℝ)),← abs_mul]
      exact mul_lt_mul_of_pos_left hEdge (Real.sqrt_pos.2 hx)
    change |z*L N p-C| < Real.sqrt x*n
    rw [← hCenter,← mul_sub,abs_mul,abs_of_pos hz]
    exact hScaled
  have hh : ENNReal.ofReal (1/2:ℝ) ≤ brownianMelonDriverLaw {p | L x p ∈ J} := by
    rw [hScaling]
    exact hk.le.trans (measure_mono_ae hIncl)
  simpa only [L,C,J,N,Nat.cast_add,Nat.cast_one,mem_ofPred_eq] using hh

theorem tsum_lt_top_of_eventually_le {a b : ℕ → ℝ≥0∞}
    (ha : ∀ k, a k < ∞) (hb : (∑' k, b k) < ∞) (hab : ∀ᶠ k in atTop, a k ≤ b k) :
    (∑' k, a k) < ∞ := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hab
  let c (k : ℕ) := if k < n then a k else 0
  have hc : (∑' k, c k) < ∞ := by
    rw [tsum_eq_sum (s := Finset.range n) (fun k hk ↦ ite_eq_right (fun h ↦ hk (Finset.mem_range.mpr h)))]
    exact ENNReal.sum_lt_top.mpr (fun k _ ↦ by simpa only [c] using
      (show (if k < n then a k else 0) < ∞ from by split <;> first | exact ha k | exact ENNReal.zero_lt_top))
  have he (k : ℕ) : a k ≤ b k+c k := by
    by_cases hk : k < n
    · simpa only [c,ite_eq_left hk] using (le_add_of_nonneg_left (show 0 ≤ b k from bot_le) : a k ≤ b k+a k)
    · exact (hn k (le_of_not_gt hk)).trans (le_add_of_nonneg_right (show 0 ≤ c k from bot_le))
  calc
    _ ≤ ∑' k, (b k+c k) := tsum_le_tsum he
    _ = (∑' k, b k) + ∑' k, c k := tsum_add
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hb,hc⟩

/-- For variance-one Brownian drivers, the Brownian main term in DOV
has summable centered deviations even at the scale without logarithms. -/
theorem brownianLastPassage_shape_tsum_lt_top {x : ℝ≥0} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    (∑' k : ℕ, brownianMelonDriverLaw {p |
      ε*(((k+1:ℕ):ℝ)^(3/7:ℝ)) <
        |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x -
          2*Real.sqrt x*Real.sqrt (((k+1:ℕ):ℝ))|}) < ∞ := by
  obtain ⟨U,_,hU⟩ := exists_eventually_brownianLastPassage_center_mass (NNReal.coe_pos.mpr hx)
  let a (k : ℕ) := brownianMelonDriverLaw {p |
    ε*(((k+1:ℕ):ℝ)^(3/7:ℝ)) <
      |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x -
        2*Real.sqrt x*Real.sqrt (((k+1:ℕ):ℝ))|}
  let C := 4*Real.exp ((Real.pi/2)^2*(x:ℝ)/2+U)
  have hC : 0 ≤ C := by positivity
  let N (k : ℕ) : ℝ := (k:ℝ)+1
  have hN : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hRate : Tendsto (fun k : ℕ ↦ (N k)^(3/7:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (3/7:ℝ))).comp hN
  have hSmall := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 7 ε hε).comp hRate).eventually_lt_const
    (show (0:ℝ) < 1 by norm_num)
  have hBound : ∀ᶠ k : ℕ in atTop, a k ≤ ENNReal.ofReal (C*(1/(N k)^3)) := by
    filter_upwards [hU,hSmall] with k hk hSmallk
    have hK : 0 < N k := by dsimp [N]; positivity
    have hPow : ((N k)^(3/7:ℝ))^(7:ℝ) = (N k)^3 := by
      rw [← Real.rpow_mul hK.le,show (3/7:ℝ)*7 = (3:ℕ) by norm_num,Real.rpow_natCast]
    change ((N k)^(3/7:ℝ))^(7:ℝ)*Real.exp (-ε*(N k)^(3/7:ℝ)) < 1 at hSmallk
    rw [hPow] at hSmallk
    have he : Real.exp (-ε*(N k)^(3/7:ℝ)) ≤ 1/(N k)^3 := by
      exact (le_div_iff₀ (pow_pos hK 3)).mpr (by linarith only [hSmallk])
    have hMain := measure_brownianLastPassage_abs_sub_gt_le k hx
      (2*Real.sqrt x*Real.sqrt (((k+1:ℕ):ℝ))) U (ε*(((k+1:ℕ):ℝ)^(3/7:ℝ))) hk
    refine hMain.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [C,N] at he ⊢
    rw [show (Real.pi/2)^2*(x:ℝ)/2+U-ε*(((k+1:ℕ):ℝ)^(3/7:ℝ)) =
      (Real.pi/2)^2*(x:ℝ)/2+U + (-ε*((k:ℝ)+1)^(3/7:ℝ)) by push_cast; ring,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left he hC
  have hSum : (∑' k : ℕ, ENNReal.ofReal (C*(1/(N k)^3))) < ∞ := by
    apply Summable.tsum_ofReal_lt_top
    simpa only [N,Nat.cast_add,Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))).mul_left C
  exact tsum_lt_top_of_eventually_le (fun _ ↦ measure_lt_top _ _) hSum hBound

end HalfSpaceKPZ.Polymer
