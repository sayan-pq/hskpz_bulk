module

public import HalfSpaceKPZ.Polymer.PolymerBridgeComparison
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Transferring annealed path tightness to quenched confinement -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Vanishing annealed mass outside a measurable good event implies that
the quenched probability of the good event tends to one in probability. -/
theorem tendstoInMeasure_kernel_event_of_annealed {ι Ω : Type*} {X : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (X i)] {l : Filter ι} (μ : Measure Ω)
    (P : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (P i)] (A : ∀ i, Set (X i))
    (mA : ∀ i, MeasurableSet (A i)) (hA : Tendsto (fun i ↦ (μ.bind (P i)) (A i)ᶜ) l (𝓝 0)) :
    TendstoInMeasure μ (fun i ω ↦ (P i ω (A i)).toReal) l (fun _ ↦ (1:ℝ)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have he : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hT := ENNReal.Tendsto.div_const (b := ENNReal.ofReal ε) hA (Or.inr he)
  have hzero : (0 : ℝ≥0∞)/ENNReal.ofReal ε = 0 := by simp [div_eq_mul_inv]
  rw [hzero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  exact Eventually.of_forall fun i ↦ by
    rw [Measure.bind_apply (mA i).compl (P i).aemeasurable]
    refine (measure_mono ?_).trans (meas_ge_le_lintegral_div
      ((P i).measurable_coe (mA i).compl).aemeasurable he ENNReal.ofReal_ne_top)
    intro ω hω
    have hle : P i ω (A i) ≤ 1 := prob_le_one
    have hr : (P i ω (A i)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    have hR : (P i ω (A i)ᶜ).toReal = 1-(P i ω (A i)).toReal := by
      rw [prob_compl_eq_one_sub (mA i),ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,ENNReal.toReal_one]
    change ε ≤ dist ((P i ω (A i)).toReal) 1 at hω
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr),neg_sub,← hR] at hω
    exact (ENNReal.ofReal_le_ofReal hω).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

private theorem tendsto_kernel_bad_of_tight {ι Ω : Type*} {X : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (X i)] {l : Filter ι} (μ : Measure Ω)
    (P : ∀ i, Kernel Ω (X i)) (A : ∀ i, Set (X i)) (S : ∀ i, X i → ℝ)
    (mS : ∀ i, Measurable (S i)) (hT : IsTightMeasureSet (range fun i ↦ (μ.bind (P i)).map (S i)))
    (r : ι → ℝ) (hr : Tendsto r l atTop)
    (hsub : ∀ᶠ i in l, (A i)ᶜ ⊆ {f | r i ≤ S i f}) :
    Tendsto (fun i ↦ (μ.bind (P i)) (A i)ᶜ) l (𝓝 0) := by
  have hBound := (tendsto_measure_norm_gt_of_isTightMeasureSet hT).comp
    (tendsto_atTop_add_const_right _ (-1:ℝ) hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  refine hsub.mono fun i hi ↦ ?_
  let Q := μ.bind (P i)
  change Q (A i)ᶜ ≤ ⨆ (ν : Measure ℝ) (_ : ν ∈ range fun j ↦ (μ.bind (P j)).map (S j)),
    ν {x | r i + -1 < ‖x‖}
  refine (show Q (A i)ᶜ ≤ Q.map (S i) {x | r i + -1 < ‖x‖} from ?_).trans ?_
  · rw [Measure.map_apply (mS i) (measurableSet_lt measurable_const continuous_norm.measurable)]
    apply measure_mono
    intro f hf
    have h := hi hf
    change r i ≤ S i f at h
    change r i + -1 < ‖S i f‖
    linarith [Real.le_norm_self (S i f)]
  · exact le_iSup₂_of_le (Q.map (S i)) ⟨i,rfl⟩ le_rfl

/-- The sup displacement of a bridge from a constant reference position,
in the designated spatial scale. -/
@[expose] noncomputable def bridgeSupDisplacement (a b : SpaceTime) (d σ : ℝ) (f : C(Icc a.2 b.2,ℝ)) : ℝ :=
  ‖f - ContinuousMap.const _ d‖/σ

private theorem measurable_bridgeSupDisplacement (a b : SpaceTime) (d σ : ℝ) :
    Measurable (bridgeSupDisplacement a b d σ) := by
  have h : Continuous (bridgeSupDisplacement a b d σ) := by unfold bridgeSupDisplacement; fun_prop
  exact h.measurable

/-- Annealed tightness of the scaled bridge supremum is sufficient for the
wall-avoiding probability required in (5.16). -/
theorem tendstoInMeasure_bridge_positive_of_sup_tight {ι : Type*} {l : Filter ι}
    (a b : ι → SpaceTime) (hab : ∀ i, (a i).2 < (b i).2)
    (P : ∀ i, Kernel (NoiseTests → ℝ) C(Icc (a i).2 (b i).2,ℝ)) [∀ i, IsMarkovKernel (P i)]
    (d σ : ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (hD : Tendsto (fun i ↦ d i/σ i) l atTop)
    (hT : IsTightMeasureSet (range fun i ↦ (whiteNoiseLaw.bind (P i)).map
      (bridgeSupDisplacement (a i) (b i) (d i) (σ i)))) :
    TendstoInMeasure whiteNoiseLaw (fun i ω ↦ (P i ω (bridgeStrictlyPositive (a i) (b i))).toReal) l
      (fun _ ↦ (1:ℝ)) := by
  refine tendstoInMeasure_kernel_event_of_annealed whiteNoiseLaw P _
    (fun i ↦ measurableSet_bridgeStrictlyPositive (a i) (b i) (hab i)) ?_
  refine tendsto_kernel_bad_of_tight whiteNoiseLaw P _ _ (fun i ↦ measurable_bridgeSupDisplacement _ _ _ _)
    hT (fun i ↦ d i/σ i) hD (Eventually.of_forall fun i ↦ ?_)
  intro f hf
  change ¬ ∀ v, 0 < f v at hf
  push Not at hf
  obtain ⟨v,hv⟩ := hf
  have h := ContinuousMap.norm_coe_le_norm (f - ContinuousMap.const _ (d i)) v
  change ‖f v-d i‖ ≤ _ at h
  change d i/σ i ≤ ‖f-ContinuousMap.const _ (d i)‖/σ i
  apply div_le_div_of_nonneg_right _ (hσ i).le
  have he : d i ≤ ‖f v-d i‖ := (by linarith : d i ≤ -(f v-d i)).trans (neg_le_abs _)
  exact he.trans h

/-- Annealed tightness of the scaled bridge supremum is sufficient for
confinement in a strip whose two walls recede in the scaled coordinates. -/
theorem tendstoInMeasure_bridge_strip_of_sup_tight {ι : Type*} {l : Filter ι}
    (a b : ι → SpaceTime) (hab : ∀ i, (a i).2 < (b i).2)
    (P : ∀ i, Kernel (NoiseTests → ℝ) C(Icc (a i).2 (b i).2,ℝ)) [∀ i, IsMarkovKernel (P i)]
    (d σ c : ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (hD : Tendsto (fun i ↦ min (d i) (c i-d i)/σ i) l atTop)
    (hT : IsTightMeasureSet (range fun i ↦ (whiteNoiseLaw.bind (P i)).map
      (bridgeSupDisplacement (a i) (b i) (d i) (σ i)))) :
    TendstoInMeasure whiteNoiseLaw (fun i ↦ bridgeStripProbability (P i) (c i)) l (fun _ ↦ (1:ℝ)) := by
  refine tendstoInMeasure_kernel_event_of_annealed whiteNoiseLaw P _
    (fun i ↦ measurableSet_bridgeInStrip (a i) (b i) (hab i) (c i)) ?_
  refine tendsto_kernel_bad_of_tight whiteNoiseLaw P _ _ (fun i ↦ measurable_bridgeSupDisplacement _ _ _ _)
    hT (fun i ↦ min (d i) (c i-d i)/σ i) hD (Eventually.of_forall fun i ↦ ?_)
  intro f hf
  change ¬ ∀ v, 0 < f v ∧ f v < c i at hf
  push Not at hf
  obtain ⟨v,hv⟩ := hf
  have hn := ContinuousMap.norm_coe_le_norm (f - ContinuousMap.const _ (d i)) v
  change ‖f v-d i‖ ≤ _ at hn
  change min (d i) (c i-d i)/σ i ≤ ‖f-ContinuousMap.const _ (d i)‖/σ i
  apply div_le_div_of_nonneg_right _ (hσ i).le
  apply le_trans _ hn
  by_cases h : 0 < f v
  · exact (min_le_right _ _).trans ((sub_le_sub_right (hv h) _).trans (Real.le_norm_self _))
  · have he : d i ≤ ‖f v-d i‖ := (by linarith : d i ≤ -(f v-d i)).trans (neg_le_abs _)
    exact (min_le_left _ _).trans he

end HalfSpaceKPZ.Polymer
