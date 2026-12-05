module

public import HalfSpaceKPZ.Probability.BrownianDrift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Brownian integral bounds for the stationary ratio comparison -/

public section

open Filter MeasureTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The short spatial window in the bound phase. -/
@[expose] noncomputable def stationaryRatioWindow (b : ℝ) : ℝ := 1/(1+b)

theorem stationaryRatioWindow_pos {b : ℝ} (hb : 0 < b) : 0 < stationaryRatioWindow b :=
  one_div_pos.mpr (by linarith)

theorem stationaryRatioWindow_le_one {b : ℝ} (hb : 0 < b) : stationaryRatioWindow b ≤ 1 := by
  unfold stationaryRatioWindow
  exact (div_le_iff₀ (show 0 < 1+b by linarith)).mpr (by linarith)

theorem mul_stationaryRatioWindow_le_one {b : ℝ} (hb : 0 < b) : b*stationaryRatioWindow b ≤ 1 := by
  unfold stationaryRatioWindow
  rw [mul_one_div]
  exact (div_le_iff₀ (show 0 < 1+b by linarith)).mpr (by linarith)

private theorem continuous_brownianExponential (p : C(ℝ≥0,ℝ)) (a : ℝ) :
    Continuous (fun x : ℝ ↦ exp (p x.toNNReal+a*x)) :=
  continuous_exp.comp ((p.continuous.comp continuous_real_toNNReal).add (continuous_id.const_mul a))

/-- The lower and upper estimates of (3.27) for the positive half-line integral. -/
theorem brownian_negative_drift_integral_bounds (p : C(ℝ≥0,ℝ)) {b M S : ℝ} (hb : 0 < b)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, |p x.toNNReal| ≤ M)
    (hS : ∀ x : ℝ≥0, p x-(b/2)*(x : ℝ) ≤ S) :
    let L := stationaryRatioWindow b
    let f (x : ℝ) := exp (p x.toNNReal-b*x)
    IntegrableOn f (Ioi (0:ℝ)) ∧
      L*exp (-M-1) ≤ (∫ x in Ioi (0:ℝ), f x) ∧
      (∫ x in Ioi (0:ℝ), f x) ≤ (2/b)*exp S := by
  intro L f
  have hL : 0 < L := stationaryRatioWindow_pos hb
  have hL₁ : L ≤ 1 := stationaryRatioWindow_le_one hb
  have hLb : b*L ≤ 1 := mul_stationaryRatioWindow_le_one hb
  have hfc : Continuous f := by
    simpa only [f,neg_mul,sub_eq_add_neg] using continuous_brownianExponential p (-b)
  let g (x : ℝ) := exp S * exp (-(b/2)*x)
  have hg : IntegrableOn g (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (show -(b/2) < 0 by linarith) 0).const_mul _
  have hfg (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : f x ≤ g x := by
    have hx₀ : 0 ≤ x := (show 0 < x from hx).le
    have h := hS x.toNNReal
    rw [Real.coe_toNNReal _ hx₀] at h
    unfold f g
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hf : IntegrableOn f (Ioi (0:ℝ)) := by
    refine hg.mono' hfc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact hfg x hx
  have hIoi : (∫ x in Ioi (0:ℝ), g x) = (2/b)*exp S := by
    unfold g
    rw [integral_const_mul,integral_exp_mul_Ioi (show -(b/2) < 0 by linarith),
      mul_zero,exp_zero]
    ring
  have hLow (x : ℝ) (hx : x ∈ Ioc (0:ℝ) L) : exp (-M-1) ≤ f x := by
    have h₁ := (abs_le.mp (hM x ⟨hx.1.le,hx.2.trans hL₁⟩)).1
    have h₂ := (mul_le_mul_of_nonneg_left hx.2 hb.le).trans hLb
    exact exp_le_exp.mpr (by linarith)
  refine ⟨hf,?_ ,(setIntegral_mono_on hf hg measurableSet_Ioi hfg).trans_eq hIoi⟩
  calc
    _ = ∫ _ in Ioc (0:ℝ) L, exp (-M-1) := by
      rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,sub_zero,
        ENNReal.toReal_ofReal hL.le]
    _ ≤ ∫ x in Ioc (0:ℝ) L, f x :=
      setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        (hf.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hLow
    _ ≤ _ := setIntegral_mono_set hf (Eventually.of_forall fun _ ↦ exp_nonneg _) (Eventually.of_forall Ioc_subset_Ioi_self)

/-- The compact-window estimates (3.28) for the Brownian integral with the
opposite drift. -/
theorem brownian_positive_drift_window_bounds (p : C(ℝ≥0,ℝ)) {b M : ℝ} (hb : 0 < b)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, |p x.toNNReal| ≤ M) :
    let L := stationaryRatioWindow b
    let f (x : ℝ) := exp (p x.toNNReal+b*x)
    IntegrableOn f (Ioc (0:ℝ) L) ∧
      L*exp (-M) ≤ (∫ x in Ioc (0:ℝ) L, f x) ∧
      (∫ x in Ioc (0:ℝ) L, f x) ≤ L*exp (M+1) := by
  intro L f
  have hL : 0 < L := stationaryRatioWindow_pos hb
  have hL₁ : L ≤ 1 := stationaryRatioWindow_le_one hb
  have hLb : b*L ≤ 1 := mul_stationaryRatioWindow_le_one hb
  have hf : IntegrableOn f (Ioc (0:ℝ) L) :=
    (continuous_brownianExponential p b).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc (a : ℝ) : IntegrableOn (fun _ : ℝ ↦ a) (Ioc (0:ℝ) L) :=
    integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have he (a : ℝ) : (∫ _ in Ioc (0:ℝ) L, a) = L*a := by
    rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hL.le]
  refine ⟨hf,?_ ,?_⟩
  · rw [← he]
    apply setIntegral_mono_on (hc _) hf measurableSet_Ioc
    intro x hx
    have h₁ := (abs_le.mp (hM x ⟨hx.1.le,hx.2.trans hL₁⟩)).1
    have h₂ := mul_nonneg hb.le hx.1.le
    exact exp_le_exp.mpr (by linarith)
  · rw [← he]
    apply setIntegral_mono_on hf (hc _) measurableSet_Ioc
    intro x hx
    have h₁ := (abs_le.mp (hM x ⟨hx.1.le,hx.2.trans hL₁⟩)).2
    have h₂ := (mul_le_mul_of_nonneg_left hx.2 hb.le).trans hLb
    exact exp_le_exp.mpr (by linarith)

end HalfSpaceKPZ.Polymer
