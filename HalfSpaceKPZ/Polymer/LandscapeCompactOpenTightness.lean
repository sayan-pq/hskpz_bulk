module

public import HalfSpaceKPZ.Polymer.LandscapeEndpointCharts
public import HalfSpaceKPZ.Polymer.LandscapePointwiseTightness
public import HalfSpaceKPZ.Polymer.CompactOpenChartTightness
public import HalfSpaceKPZ.Polymer.FinitePrefixTail
import HalfSpaceKPZ.Polymer.BulkRescaledFields
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Compact-open tightness for the full-space landscape-scaled SHE -/

noncomputable section

public section

open Filter MeasureTheory Real Set TopologicalSpace Topology
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem eventually_landscapeScale_large {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, 1 ≤ T n ∧ 4 ≤ (T n*d/2)^(1/3:ℝ) := by
  filter_upwards [hT.eventually (eventually_ge_atTop (max 1 (128/d)))] with n hn
  refine ⟨(le_max_left _ _).trans hn,?_⟩
  have h := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hn)
  have h64 : (64:ℝ)^(1/3:ℝ) = 4 := by
    rw [show (64:ℝ)=(4:ℝ)^3 by norm_num,← rpow_natCast_mul (by norm_num : (0:ℝ)≤4),
      show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,rpow_one]
  rw [← h64]
  exact rpow_le_rpow (by norm_num) (by linarith) (by norm_num)

private theorem isOpen_chart_oscillation_event {X U : Type*} [TopologicalSpace X]
    [PseudoMetricSpace U] (P : C(U,X)) (r δ : ℝ) :
    IsOpen {f : C(X,ℝ) | ∃ u v, dist u v < δ ∧ r < |f (P u)-f (P v)|} := by
  let I := {q : U × U // dist q.1 q.2 < δ}
  have h : {f : C(X,ℝ) | ∃ u v, dist u v < δ ∧ r < |f (P u)-f (P v)|} =
      ⋃ q : I, {f : C(X,ℝ) | r < |f (P q.val.1)-f (P q.val.2)|} := by
    ext f
    constructor
    · rintro ⟨u,v,hd,hb⟩
      exact mem_iUnion.mpr ⟨⟨(u,v),hd⟩,hb⟩
    · intro h
      obtain ⟨q,hq⟩ := mem_iUnion.mp h
      exact ⟨q.val.1,q.val.2,q.property,hq⟩
  rw [h]
  exact isOpen_iUnion fun q => isOpen_lt continuous_const
    (continuous_abs.comp ((continuous_eval_const _).sub (continuous_eval_const _)))

/-- Conditional on the scalar SHE crossover identity, every sequence of
positive landscape scales tending to infinity has tight compact-open
full-space height laws. -/
theorem isTightMeasureSet_landscapeSHEHeight_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (mX : ∀ n, Measurable (X n))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω) :
    IsTightMeasureSet (range fun n => whiteNoiseLaw.map (X n)) := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  let : Nonempty (SHEEndpointDomain univ) := ⟨⟨((0,0),(0,1)),mem_univ _,mem_univ _,zero_lt_one⟩⟩
  obtain ⟨S,hS,hCover⟩ := exists_countable_landscapeEndpointChart_cover
  let : Countable S := hS.to_subtype
  let P (b : S) := b.val.point
  have hCover' (e : SHEEndpointDomain univ) : ∃ b : S, range (P b) ∈ 𝓝 e := by
    obtain ⟨b,hb,he⟩ := hCover e
    exact ⟨⟨b,hb⟩,he⟩
  refine isTightMeasureSet_range_map_continuousMap_of_chart_moduli P
    (fun b => b.val.injective_point) hCover' (fun _ => whiteNoiseLaw) X mX ?_ ?_
  · intro e ε hε
    obtain ⟨B,hB⟩ := exists_measure_landscapeSHEHeight_abs_gt_le_of_crossoverLaw Z mZ hLaw e hε
    let E (n k : ℕ) := {ω | (k:ℝ) < |X n ω e|}
    have mE (n k : ℕ) : NullMeasurableSet (E n k) whiteNoiseLaw :=
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((continuous_eval_const e).measurable.comp (mX n)))).nullMeasurableSet
    have hAnti (n : ℕ) : Antitone (E n) := by
      intro k l hkl ω hω
      change (l:ℝ) < |X n ω e| at hω
      change (k:ℝ) < |X n ω e|
      exact lt_of_le_of_lt (Nat.cast_le.mpr hkl) hω
    have hEmpty (n : ℕ) : ⋂ k, E n k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      obtain ⟨k,hk⟩ := exists_nat_gt |X n ω e|
      exact (not_lt_of_ge hk.le) (mem_iInter.mp hω k)
    have hEvt : ∃ k : ℕ, ∀ᶠ n in atTop, whiteNoiseLaw (E n k) ≤ ε := by
      obtain ⟨k,hk⟩ := exists_nat_gt B
      refine ⟨k,?_⟩
      filter_upwards [eventually_landscapeScale_large hScale (sub_pos.mpr e.property.2.2)] with n hn
      refine (measure_mono_ae (t := {ω | B < |landscapeSHEHeight Z (hT n) e ω|}) ?_).trans
        (hB (hT n) hn.2)
      filter_upwards [hX n] with ω hω hK
      exact (hω e) ▸ (hk.trans (show (k:ℝ) < |X n ω e| from hK))
    obtain ⟨k,hk⟩ := exists_uniform_measure_le_of_eventually_of_decreasing
      (fun _ => whiteNoiseLaw) E mE hAnti hEmpty hε hEvt
    exact ⟨k,hk⟩
  · intro b r hr ε hε
    let a := b.val.lower
    let w := b.val.width
    let hW (i : Fin 4) : 0 ≤ w i ∧ w i ≤ 1 := ⟨(b.val.width_pos i).le,b.val.width_le i⟩
    let hSep := b.val.time_separated
    let U := UnitCube (Fin 4)
    let ρ (k : ℕ) := (1/2:ℝ)^k
    have hρ (k : ℕ) : 0 < ρ k := by unfold ρ; positivity
    have hρLim : Tendsto ρ atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    let E (n k : ℕ) := {ω | ∃ u v : U, dist u v < ρ k ∧ r < |X n ω (P b u)-X n ω (P b v)|}
    have mE (n k : ℕ) : NullMeasurableSet (E n k) whiteNoiseLaw :=
      ((mX n) ((isOpen_chart_oscillation_event (P b) r (ρ k)).measurableSet)).nullMeasurableSet
    have hAnti (n : ℕ) : Antitone (E n) := by
      intro k l hkl ω
      rintro ⟨u,v,hd,hm⟩
      exact ⟨u,v,hd.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkl),hm⟩
    have hEmpty (n : ℕ) : ⋂ k, E n k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have hC := CompactSpace.uniformContinuous_of_continuous ((X n ω).continuous.comp (P b).continuous)
      obtain ⟨d,hd,hMod⟩ := Metric.uniformContinuous_iff.mp hC r hr
      obtain ⟨k,hk⟩ := (hρLim.eventually_lt_const hd).exists
      obtain ⟨u,v,huv,hbad⟩ := mem_iInter.mp hω k
      have h := hMod (huv.trans hk)
      rw [Real.dist_eq] at h
      exact (not_lt_of_ge h.le) hbad
    obtain ⟨B,hB,C,hC,hBox⟩ :=
      exists_landscapeSHE_compactBox_modulus_of_crossoverLaw Z mZ hLaw a w hW hSep
    have hBoundLim : Tendsto (fun k : ℕ => B/(((2:ℝ)^k)^(1/16:ℝ))) atTop (𝓝 0) := by
      have hA : Tendsto (fun k : ℕ => ((2:ℝ)^k)^(1/16:ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hA).const_mul B
    have hProbLim : Tendsto (fun k : ℕ => C*(1/2:ℝ≥0∞)^k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
          (Or.inr hC)
    have hEvt : ∃ k : ℕ, ∀ᶠ n in atTop, whiteNoiseLaw (E n k) ≤ ε := by
      obtain ⟨k,hk,hkR,hkP⟩ := (hBox.and ((hBoundLim.eventually_lt_const hr).and
        (hProbLim.eventually_lt_const hε))).exists
      refine ⟨k,?_⟩
      filter_upwards [eventually_landscapeScale_large hScale (sub_pos.mpr hSep)] with n hn
      let H (u : U) := landscapeSHEHeight Z (hT n) (P b u)
      refine ((measure_mono_ae (t := {ω | ∃ u v : U,
        (∀ j, |(u j:ℝ)-(v j:ℝ)| ≤ 1/(2:ℝ)^k) ∧
        B/(((2:ℝ)^k)^(1/16:ℝ)) < |H u ω-H v ω|}) ?_).trans
          (hk (hT n) hn.1 hn.2)).trans hkP.le
      filter_upwards [hX n] with ω hω hBad
      obtain ⟨u,v,hd,hbad⟩ := hBad
      rw [hω,hω] at hbad
      refine ⟨u,v,?_,hkR.trans hbad⟩
      intro j
      have h := (dist_pi_lt_iff (hρ k)).mp hd j
      change |(u j:ℝ)-(v j:ℝ)| < ρ k at h
      simpa only [ρ,div_pow,one_pow] using h.le
    obtain ⟨k,hk⟩ := exists_uniform_measure_le_of_eventually_of_decreasing
      (fun _ => whiteNoiseLaw) E mE hAnti hEmpty hε hEvt
    exact ⟨ρ k,hρ k,hk⟩

end HalfSpaceKPZ.Polymer
