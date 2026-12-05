module

public import HalfSpaceKPZ.Polymer.HalfBrownianCompactUpperTail
public import HalfSpaceKPZ.Polymer.HalfBrownianUpperTail
public import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Analysis.PSeries

/-! # Two-sided half-Brownian height tightness -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The crossover lower tail and uniform first-block upper tail give the
exact half-Brownian tightness input along every diverging time sequence. -/
theorem isTightMeasureSet_halfBrownianHeightScale_of_unit_mass
    (t : ℕ → ℝ) (ht : ∀ N, 0 < t N) (hT : Tendsto t atTop atTop)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) {C : ℝ}
    (hUnit : ∀ᶠ N in atTop, ∀ q : ℝ, 0 < q → let s := (t N)^(1/3:ℝ)
      whiteNoiseLaw {ω | exp (-(t N)/24+(3*q+2)*s) <
        fullSHEInitialMass (ht N) F (Ioc 0 (s^2)) 0 (fun _ ↦ 0) ω} ≤ ENNReal.ofReal (C/q^2)) :
    IsTightMeasureSet (range fun N ↦ brownianNoiseLaw.map (halfBrownianHeightScale (ht N) F)) := by
  let X N := halfBrownianHeightScale (ht N) F
  let ρ N := brownianNoiseLaw.map (X N)
  have mX N : Measurable (X N) := by
    unfold X halfBrownianHeightScale
    exact (((measurable_fullHalfBrownianMass (ht N) F mF 0 0).log.add measurable_const).div_const _)
  let _ (N : ℕ) : IsFiniteMeasure (ρ N) := by unfold ρ; infer_instance
  obtain ⟨D,_,hLow⟩ := exists_halfBrownianHeightScale_lower_tail_of_crossoverLaw F mF hLaw
  have hS : ∀ᶠ N in atTop, 1 ≤ (t N)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT).eventually_ge_atTop 1
  have hκ : ∀ᶠ N in atTop, 4 ≤ (t N/2)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp
      (hT.atTop_div_const (by norm_num : (0:ℝ) < 2))).eventually_ge_atTop 4
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  rw [tendsto_order]
  refine ⟨fun _ h ↦ (not_lt_of_ge bot_le h).elim,?_⟩
  intro δ hδ
  let g (n : ℕ) := ENNReal.ofReal (C/(n:ℝ)^2)
  have hg : (∑' n, g n) ≠ ⊤ := by
    apply Summable.tsum_ofReal_ne_top
    simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left C
  have hG := ENNReal.tendsto_sum_nat_add g hg
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (D/(n:ℝ)^2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,pow_two] using ENNReal.tendsto_ofReal ((hN.atTop_mul_atTop₀ hN).const_div_atTop D)
  have hExp : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (exp (-2*n))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_apply] using ENNReal.tendsto_ofReal
      (tendsto_exp_atBot.comp (hN.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0)))
  let e (n : ℕ) := (ENNReal.ofReal (exp (-2*n)) + ∑' j : ℕ, g (j+n)) + ENNReal.ofReal (D/(n:ℝ)^2)
  have he : Tendsto e atTop (𝓝 0) := by simpa only [add_zero] using (hExp.add hG).add hD
  obtain ⟨n,hn₀,hn⟩ := ((eventually_gt_atTop (0:ℕ)).and (he.eventually_lt_const hδ)).exists
  have hnPos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  filter_upwards [eventually_ge_atTop (4*(n:ℝ)+17)] with r hr
  refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) hn
  filter_upwards [hS,hκ,hUnit] with N hs hk hu
  let A := {z | (4*(n:ℝ)+17) < X N z}
  let B := {z | X N z < -(2*(n:ℝ)+2)}
  have hA : brownianNoiseLaw A ≤ ENNReal.ofReal (exp (-2*(n:ℝ))) + ∑' j : ℕ, g (j+n) := by
    simpa only [A,X,g,Nat.cast_add,add_comm (n:ℝ)] using
      measure_halfBrownianHeightScale_gt_le_of_unit_mass (ht N) hs hnPos F mF hu
  have hB := hLow (t N) (ht N) hk (n:ℝ) hnPos
  have hMap : ρ N {x | r < ‖x‖} = brownianNoiseLaw {z | r < ‖X N z‖} :=
    Measure.map_apply (mX N) (measurableSet_lt measurable_const continuous_norm.measurable)
  rw [hMap]
  refine ((measure_mono (t := A ∪ B) ?_).trans (measure_union_le _ _)).trans (add_le_add hA hB)
  intro z hz
  simp only [mem_ofPred_eq,Real.norm_eq_abs,lt_abs] at hz
  rcases hz with hp | hp
  · exact Or.inl (hr.trans_lt hp)
  · exact Or.inr (by change X N z < _; linarith)

/-- The exact finite-time narrow-wedge crossover law implies the half-Brownian
tightness used in the bound-phase integrated comparison. -/
theorem isTightMeasureSet_halfBrownianHeightScale_of_crossoverLaw
    (t : ℕ → ℝ) (ht : ∀ N, 0 < t N) (hT : Tendsto t atTop atTop)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) :
    IsTightMeasureSet (range fun N ↦ brownianNoiseLaw.map (halfBrownianHeightScale (ht N) F)) := by
  obtain ⟨C,_,hBound⟩ := exists_fullSHEInitialUnitMass_upper_tail_of_crossoverLaw F mF hLaw
  apply isTightMeasureSet_halfBrownianHeightScale_of_unit_mass t ht hT F mF hLaw (C := C)
  have hκ : ∀ᶠ N in atTop, 4 ≤ (t N/2)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp
      (hT.atTop_div_const (by norm_num : (0:ℝ) < 2))).eventually_ge_atTop 4
  exact hκ.mono fun N hN ↦ hBound (t N) (ht N) hN

end HalfSpaceKPZ.Polymer
