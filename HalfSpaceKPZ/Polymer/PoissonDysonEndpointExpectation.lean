module

public import HalfSpaceKPZ.Polymer.PoissonDysonFloorGridLimit
import HalfSpaceKPZ.Polymer.OConnellYorPoissonDysonBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Exact expectations under the transformed Poisson endpoint laws -/

noncomputable section
public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyPoissonizedDyson_complement {m : ℕ} (hm : 0<m) (r : ℝ≥0)
    (a : OYParticleConfiguration m) (f : OYParticleConfiguration m → ℝ)
    (hf : ∀ b, f b ∈ Icc (0:ℝ) 1) :
    oyPoissonizedDyson r (fun b ↦ 1-f b) a = 1-oyPoissonizedDyson r f a := by
  have hp : Summable fun n : ℕ ↦ (poissonMeasure r).real {n} :=
    summable_measure_toReal (fun _ ↦ measurableSet_singleton _) (fun _ _ h ↦ disjoint_singleton.mpr h)
  have hpOne : (∑' n : ℕ, (poissonMeasure r).real {n})=1 := by
    have h := measure_iUnion (μ := poissonMeasure r) (f := fun n : ℕ ↦ {n})
      (fun _ _ h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)
    rw [iUnion_of_singleton,measure_univ] at h
    simp only [measureReal_def,← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _),← h,ENNReal.toReal_one]
  have hP (n : ℕ) : oyDysonStep^[n] f a ∈ Icc (0:ℝ) 1 := by
    refine ⟨oyDysonStep_iterate_nonneg hm (fun b ↦ (hf b).1) n a,?_⟩
    have h := (oyDysonStep_monotone.iterate n (show f≤fun _ ↦ 1 from fun b ↦ (hf b).2)) a
    rwa [oyDysonStep_iterate_const hm] at h
  have hs := hp.of_nonneg_of_le
    (fun n ↦ mul_nonneg measureReal_nonneg (hP n).1)
    (fun n ↦ mul_le_of_le_one_right measureReal_nonneg (hP n).2)
  unfold oyPoissonizedDyson
  have he (n : ℕ) : (poissonMeasure r).real {n} * oyDysonStep^[n] (fun b ↦ 1-f b) a =
      (poissonMeasure r).real {n} - (poissonMeasure r).real {n} * oyDysonStep^[n] f a := by
    change _ * oyDysonStep^[n] ((fun _ ↦ 1)-f) a = _
    rw [oyDysonStep_iterate_sub,oyDysonStep_iterate_const hm]
    simp [mul_sub]
  simp_rw [he]
  rw [hp.tsum_sub hs,hpOne]

/-- Integrating a bounded nonnegative test of the centered endpoint
is exactly the backward Poissonized Dyson operator on its lattice test. -/
theorem integral_poissonDysonEndpointMeasure_atRate {m : ℕ} (hm : 0<m) (N : ℕ) (rate : ℝ≥0)
    {s t : ℝ} (hst : s≤t) (a : OYParticleConfiguration m) (f : (Fin m → ℝ) → ℝ)
    (mf : Measurable f) (hf : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    (∫ y, f y ∂poissonDysonEndpointMeasure_atRate N rate s t a) =
      oyPoissonizedDyson ((m:ℝ≥0)*rate*(t-s).toNNReal) (fun b ↦ f (poissonDysonCenter N t b)) a := by
  let μ := poissonDysonEndpointMeasure_atRate N rate s t a
  have := isProbabilityMeasure_poissonDysonEndpointMeasure_atRate hm N rate hst a
  have : Countable (OYParticleConfiguration m) :=
    Function.Injective.countable (f := OYParticleConfiguration.level)
      (fun _ _ h ↦ OYParticleConfiguration.ext h)
  have hLower (g : (Fin m → ℝ) → ℝ) (hg : ∀ y, g y ∈ Icc (0:ℝ) 1) :
      (∫ y, g y ∂μ) ≤ oyPoissonizedDyson ((m:ℝ≥0)*rate*(t-s).toNNReal)
        (fun b ↦ g (poissonDysonCenter N t b)) a := by
    let M (b : OYParticleConfiguration m) := oyPoissonDysonTransition rate (t-s) a b
    have hM (b) : 0≤M b := oyPoissonDysonTransition_nonneg rate (sub_nonneg.mpr hst) a b
    have hMeas : (∫ y, g y ∂μ) = ∑' b, M b*g (poissonDysonCenter N t b) := by
      unfold μ poissonDysonEndpointMeasure_atRate
      rw [integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
      refine tsum_congr (fun b ↦ ?_)
      change (ENNReal.ofReal (M b)).toReal • _ = M b * _
      rw [ENNReal.toReal_ofReal (hM b),smul_eq_mul]
    have hS₀ : Summable M := by
      have hMM : (∑' b, ENNReal.ofReal (M b))≠∞ := by
        rw [tsum_ofReal_oyPoissonDysonTransition hm rate (sub_nonneg.mpr hst) a]
        exact ENNReal.one_ne_top
      simpa only [ENNReal.toReal_ofReal (hM _)] using ENNReal.summable_toReal hMM
    have hS : Summable (fun b ↦ M b*g (poissonDysonCenter N t b)) :=
      hS₀.of_nonneg_of_le (fun b ↦ mul_nonneg (hM b) (hg _).1)
        (fun b ↦ mul_le_of_le_one_right (hM b) (hg _).2)
    rw [hMeas]
    apply le_of_tendsto hS.hasSum
    exact Eventually.of_forall (fun S ↦ sum_oyPoissonDysonTransition_mul_le_poissonized hm rate
      (sub_nonneg.mpr hst) a S (fun _ ↦ (hg _).1) (fun _ ↦ (hg _).2))
  change (∫ y, f y ∂μ) = _
  apply le_antisymm (hLower f hf)
  have hc := hLower (fun y ↦ 1-f y) (fun y ↦
    ⟨sub_nonneg.mpr (hf y).2,sub_le_self _ (hf y).1⟩)
  have hI : Integrable f μ := (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hf y).1]; exact (hf y).2)
  rw [integral_sub (integrable_const _) hI,integral_const,probReal_univ,one_smul,
    oyPoissonizedDyson_complement hm _ a _ (fun b ↦ hf _)] at hc
  linarith only [hc]

end HalfSpaceKPZ.Polymer
