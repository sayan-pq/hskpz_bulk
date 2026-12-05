module

public import HalfSpaceKPZ.Polymer.CompactOpenChartTightness
public import HalfSpaceKPZ.Polymer.DyadicCubeChaining
public import HalfSpaceKPZ.Polymer.DyadicPathTightness
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Tightness of continuous paths from a uniform fourth-moment modulus -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem measure_abs_gt_le_of_pow_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) (mf : Measurable f) (hf : Integrable (fun x => f x^4) μ) {K r : ℝ}
    (hK : (∫ x, f x^4 ∂μ) ≤ K) (hr : 0 < r) :
    μ {x | r < |f x|} ≤ ENNReal.ofReal (K/r^4) := by
  have hr₄ : 0 < r^4 := by positivity
  have hA : {x | r < |f x|} ⊆ {x | ENNReal.ofReal (r^4) ≤ ENNReal.ofReal (f x^4)} := by
    intro x hx
    change ENNReal.ofReal (r^4) ≤ ENNReal.ofReal (f x^4)
    apply ENNReal.ofReal_le_ofReal
    have h := pow_le_pow_left₀ hr.le (le_of_lt (show r < |f x| from hx)) 4
    simpa only [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs] using h
  refine (measure_mono hA).trans ((meas_ge_le_lintegral_div
    ((mf.pow_const 4).ennreal_ofReal.aemeasurable) (ENNReal.ofReal_pos.mpr hr₄).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ => by positivity),
    ← ENNReal.ofReal_div_of_pos hr₄]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hK hr₄.le)

/-- On a compact interval, a uniform fourth-moment modulus of order two
and bounded starting values yield tightness of the continuous path laws. -/
theorem isTightMeasureSet_unitIntervalPaths_of_fourth_moment
    (μ : ℕ → Measure UnitIntervalRealPath) [∀ n, IsProbabilityMeasure (μ n)]
    {C R : ℝ} (hC : 0 ≤ C)
    (hstart : ∀ n, ∀ᵐ f ∂μ n, |f ⟨0,by simp⟩| ≤ R)
    (hFourth : ∀ n (s t : Icc (0:ℝ) 1), Integrable (fun f : UnitIntervalRealPath => (f t-f s)^4) (μ n) ∧
      (∫ f : UnitIntervalRealPath, (f t-f s)^4 ∂μ n) ≤ C*((t:ℝ)-(s:ℝ))^2) :
    IsTightMeasureSet (range μ) := by
  classical
  let U := Icc (0:ℝ) 1
  let X := UnitIntervalRealPath
  let q : ℝ := 9/10
  let r : ℝ := 1/(2*q^4)
  have hq : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hr : 0 ≤ r := by norm_num [r,q]
  have hr₁ : r < 1 := by norm_num [r,q]
  have hT := isTightMeasureSet_range_map_continuousMap_of_chart_moduli
    (X := U) (U := U) (Ω := X) (I := Unit)
    (fun _ => ContinuousMap.id U) (fun _ => Function.injective_id)
    (fun x => ⟨(),by simp⟩) μ (fun _ => id) (fun _ => measurable_id) ?_ ?_
  · simpa only [Measure.map_id] using hT
  · intro t ε hε
    obtain ⟨B,hB,hM⟩ : ∃ B : ℝ, 0 < B ∧ ENNReal.ofReal (C/B^4) ≤ ε := by
      have ht : Tendsto (fun B : ℝ => ENNReal.ofReal (C/B^4)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_pow_atTop (by decide : 4 ≠ 0)).const_div_atTop C)
      exact ((ht.eventually_lt_const hε).and (eventually_gt_atTop (0:ℝ))).exists.imp (fun _ h => ⟨h.2,h.1.le⟩)
    refine ⟨R+B,fun n => ?_⟩
    let s : U := ⟨0,show (0:ℝ) ∈ Icc 0 1 by norm_num⟩
    have hMₙ : μ n {f | R+B < |f t|} ≤ μ n {f | B < |f t-f s|} := by
      apply measure_mono_ae
      filter_upwards [hstart n] with f hf hft
      change R+B < |f t| at hft
      have h := abs_add_le (f t-f s) (f s)
      rw [sub_add_cancel] at h
      linarith
    refine hMₙ.trans ((measure_abs_gt_le_of_pow_four _
      ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)) (hFourth n s t).1 ?_ hB).trans hM)
    refine (hFourth n s t).2.trans ?_
    change C*(t.val-0)^2 ≤ C
    nlinarith [t.property.1,t.property.2,mul_nonneg hC (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))]
  · intro _ η hη ε hε
    obtain ⟨M,hM,hMε⟩ : ∃ M : ℝ, 0 < M ∧ ENNReal.ofReal (6*C/M^4/(1-r)) ≤ ε := by
      have ht : Tendsto (fun M : ℝ => ENNReal.ofReal (6*C/M^4/(1-r))) atTop (𝓝 0) := by
        simpa only [Pi.div_apply,Function.comp_def,zero_div,ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((tendsto_pow_atTop (by decide : 4 ≠ 0)).const_div_atTop (6*C)).div_const (1-r))
      exact ((ht.eventually_lt_const hε).and (eventually_gt_atTop (0:ℝ))).exists.imp (fun _ h => ⟨h.2,h.1.le⟩)
    obtain ⟨N,hN⟩ : ∃ N : ℕ, M*q^N+2*(M*q^(N+1)/(1-q)) < η := by
      have hq₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁
      have hq' := hq₀.const_mul M
      have ht := hq'.add (((hq'.comp (tendsto_add_atTop_nat 1)).div_const (1-q)).const_mul 2)
      simp only [mul_zero,zero_div,add_zero] at ht
      exact (ht.eventually_lt_const hη).exists
    refine ⟨1/(2:ℝ)^N,by positivity,fun k => ?_⟩
    let J (n : ℕ) := DyadicCubeGrid (Fin 1) n × (Fin 1 → Fin 3)
    let a (n : ℕ) (j : J n) := dyadicCubePoint n j.1 0
    let b (n : ℕ) (j : J n) := dyadicCubePoint n (dyadicCubeNeighbor j.1 j.2) 0
    let E (n : ℕ) (j : J n) := {f : X | M*q^n < |f (b n j)-f (a n j)|}
    have hS : {f : X | ∃ u v : U, dist u v < 1/(2:ℝ)^N ∧ η < |f u-f v|}
        ⊆ ⋃ n : ℕ, ⋃ j : J n, E n j := by
      rintro f ⟨u,v,huv,hbad⟩
      by_contra hf
      let g (p : UnitCube (Fin 1)) := f (p 0)
      have hg : Continuous g := f.continuous.comp (continuous_apply 0)
      have hdy : ∀ n ≥ N, ∀ i c, ‖g (dyadicCubePoint n (dyadicCubeNeighbor i c))-g (dyadicCubePoint n i)‖ ≤ M*q^n := by
        intro n hn i c
        rw [Real.norm_eq_abs]
        exact le_of_not_gt fun h => hf (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨(i,c),h⟩⟩)
      have hw := norm_cube_sub_le_of_dyadic_neighbors g hg N hM.le hq.le hq₁ hdy
        (fun _ => u) (fun _ => v) (fun _ => huv.le)
      exact (not_lt_of_ge ((hw.trans hN.le))) hbad
    have hE (n : ℕ) (j : J n) : μ k (E n j) ≤
        ENNReal.ofReal (C/M^4*(1/(4*q^4))^n) := by
      have hdiff := dyadicCubeNeighbor_close j.1 j.2 0
      have hK : (∫ f : X, (f (b n j)-f (a n j))^4 ∂μ k) ≤ C*(1/(2:ℝ)^n)^2 :=
        (hFourth k (a n j) (b n j)).2.trans (mul_le_mul_of_nonneg_left
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2) hC)
      have hv := measure_abs_gt_le_of_pow_four _
        ((ContinuousMap.measurable_eval (b n j)).sub (ContinuousMap.measurable_eval (a n j)))
        (hFourth k (a n j) (b n j)).1 hK (show 0 < M*q^n by positivity)
      convert hv using 2
      simp only [div_pow,one_pow,mul_pow,pow_right_comm (2:ℝ) n 2,pow_right_comm q n 4]
      norm_num
      field_simp [hM.ne',hq.ne']
    have hsum (n : ℕ) : (∑' j : J n, μ k (E n j)) ≤ ENNReal.ofReal (6*C/M^4*r^n) := by
      refine (tsum_le_tsum (hE n)).trans ?_
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hcard : Fintype.card (J n) ≤ 6*(2^n) := by
        simp [J]
        have hp : 0 < (2:ℕ)^n := by positivity
        omega
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (6*(2:ℝ)^n)*(C/M^4*(1/(4*q^4))^n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = _ := by
          unfold r
          rw [show (1/(2*q^4))^n = (2*(1/(4*q^4)))^n by congr 1; ring,
            mul_pow]
          ring
    apply (measure_mono hS).trans
    refine ((measure_iUnion_le _).trans (tsum_le_tsum fun n => (measure_iUnion_le _).trans (hsum n))).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hr hr₁).mul_left (6*C/M^4)),tsum_mul_left,
      tsum_geometric_of_lt_one hr hr₁,← div_eq_mul_inv]
    exact hMε

end HalfSpaceKPZ.Polymer
