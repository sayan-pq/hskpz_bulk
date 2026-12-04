module

public import HalfSpaceKPZ.Heat.TimeSimplex
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product-measure time simplex with a weighted final gap -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- The gap power formed using the nonnegative part of a real input. -/
@[expose] def gapPower (q u : ℝ) : ℝ := ((ENNReal.ofReal u) ^ q).toReal

theorem gapPower_eq (q : ℝ) {u : ℝ} (hu : 0 < u) : gapPower q u = u ^ q := by
  rw [gapPower, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hu.le]

theorem measurable_gapPower (q : ℝ) : Measurable (gapPower q) :=
  ENNReal.measurable_toReal.comp ((ENNReal.continuous_rpow_const (y := q)).measurable.comp
    ENNReal.continuous_ofReal.measurable)

/-- The ordered product of time-gap powers with the final gap allowed a
distinct exponent. Each earlier gap contributes an inverse square root. -/
@[expose] def timeGapChain (β : ℝ) : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ
  | 0, s, t, _ => gapPower (β - 1) (t-s)
  | n+1, s, t, τ =>
    if τ 0 ∈ Ioo s t then gapPower ((1 / 2 : ℝ)-1) (τ 0-s) * timeGapChain β n (τ 0) t (τ ∘ Fin.succ)
    else 0

theorem timeGapChain_zero (β s t : ℝ) (h : s < t) (τ : Fin 0 → ℝ) :
    timeGapChain β 0 s t τ = (t-s) ^ (β-1) :=
  gapPower_eq _ (sub_pos.mpr h)

theorem timeGapChain_succ (β s t : ℝ) (n : ℕ) (τ : Fin (n+1) → ℝ)
    (h : τ 0 ∈ Ioo s t) :
    timeGapChain β (n+1) s t τ = (τ 0-s) ^ ((1/2:ℝ)-1) * timeGapChain β n (τ 0) t (τ ∘ Fin.succ) := by
  rw [timeGapChain, ite_eq_left h, gapPower_eq _ (sub_pos.mpr h.1)]

theorem measurable_timeGapChain (β : ℝ) (n : ℕ) :
    Measurable (fun y : ℝ × ℝ × (Fin n → ℝ) ↦ timeGapChain β n y.1 y.2.1 y.2.2) := by
  induction n with
  | zero => exact (measurable_gapPower _).comp (measurable_snd.fst.sub measurable_fst)
  | succ n ih =>
    have h₀ : Measurable (fun y : ℝ × ℝ × (Fin (n+1) → ℝ) ↦ y.2.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd.snd
    have ht : Measurable (fun y : ℝ × ℝ × (Fin (n+1) → ℝ) ↦ y.2.2 ∘ Fin.succ) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd.snd
    simp only [timeGapChain]
    exact Measurable.ite ((measurableSet_lt measurable_fst h₀).inter
      (measurableSet_lt h₀ measurable_snd.fst))
      (((measurable_gapPower _).comp (h₀.sub measurable_fst)).mul
        (ih.comp (h₀.prodMk (measurable_snd.fst.prodMk ht)))) measurable_const

theorem timeGapChain_nonneg (β : ℝ) (n : ℕ) (s t : ℝ) (τ : Fin n → ℝ) :
    0 ≤ timeGapChain β n s t τ := by
  induction n generalizing s t with
  | zero => exact ENNReal.toReal_nonneg
  | succ n ih =>
    rw [timeGapChain]
    split
    · exact mul_nonneg ENNReal.toReal_nonneg (ih _ _ _)
    · exact le_rfl

private theorem integral_timeGapChainStep (β : ℝ) (n : ℕ) {s t : ℝ} (hst : s < t) :
    (∫ u in Ioo s t, (u-s)^((1/2:ℝ)-1) * timeGapIntegral β (List.replicate n (1/2)) (t-u)) =
      timeGapIntegral β (List.replicate (n+1) (1/2)) (t-s) := by
  rw [List.replicate_succ, timeGapIntegral]
  let F (v : ℝ) := v ^ ((1/2:ℝ)-1) * timeGapIntegral β (List.replicate n (1/2)) (t-s-v)
  have h : (∫ u in Ioo s t, F (u-s)) = ∫ v in Ioo 0 (t-s), F v := by
    rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hst.le,
      intervalIntegral.integral_comp_sub_right, sub_self,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hst.le)]
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u _
  dsimp only [F]
  rw [show t-s-(u-s) = t-u by ring]

private theorem integrableOn_timeGapChainStep {β : ℝ} (hβ : 0 < β) (n : ℕ)
    {s t : ℝ} (hst : s < t) :
    IntegrableOn (fun u ↦ (u-s)^((1/2:ℝ)-1) * timeGapIntegral β (List.replicate n (1/2)) (t-u))
      (Ioo s t) := by
  let b := (n : ℝ) / 2 + β
  let C := Real.Gamma (1/2) ^ n * Real.Gamma β / Real.Gamma b
  have hb : 0 < b := by dsimp only [b]; positivity
  have h₀ := integrableOn_rpow_mul_sub_rpow (a := 1 / 2) (b := b) (by norm_num) hb (sub_pos.mpr hst)
  rw [IntegrableOn, restrict_Ioo_eq_restrict_Ioc, ← IntegrableOn,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hst.le)] at h₀
  have h₁ := (h₀.comp_sub_right s).1
  rw [zero_add, sub_add_cancel] at h₁
  refine (integrableOn_congr_fun ?_ measurableSet_Ioo).mp ((h₁.mono_set Ioo_subset_Ioc_self).mul_const C)
  intro u hu
  change (u-s)^((1/2:ℝ)-1) * (t-s-(u-s))^(b-1) * C =
    (u-s)^((1/2:ℝ)-1) * timeGapIntegral β (List.replicate n (1/2)) (t-u)
  rw [timeGapIntegral_replicate_half_eq hβ (sub_pos.mpr hu.2), show t-s-(u-s) = t-u by ring]
  dsimp only [C,b]
  ring

/-- The iterated Beta integral agrees with the full product-measure integral
on ordered insertion times. -/
theorem integrable_timeGapChain {β : ℝ} (hβ : 0 < β) (n : ℕ) {s t : ℝ} (hst : s < t) :
    Integrable (timeGapChain β n s t) volume ∧
      (∫ τ, timeGapChain β n s t τ) = timeGapIntegral β (List.replicate n (1/2)) (t-s) := by
  induction n generalizing s t with
  | zero =>
    have : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
      ⟨Measure.pi_empty_univ (fun _ : Fin 0 ↦ volume)⟩
    simp only [timeGapChain_zero β s t hst, List.replicate_zero, timeGapIntegral]
    exact ⟨integrable_const _, by simp [integral_const, measureReal_def]⟩
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
    have he : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).symm e
    let G (p : ℝ × (Fin n → ℝ)) :=
      if p.1 ∈ Ioo s t then (p.1-s)^((1/2:ℝ)-1) * timeGapChain β n p.1 t p.2 else 0
    have hEq : timeGapChain β (n+1) s t ∘ e.symm = G := by
      funext p
      change timeGapChain β (n+1) s t (e.symm p) = _
      rw [show e.symm p = Fin.cons p.1 p.2 by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]]
      by_cases hp : p.1 ∈ Ioo s t
      · rw [timeGapChain_succ β s t n (Fin.cons p.1 p.2)
          (show ((Fin.cons p.1 p.2) : Fin (n+1) → ℝ) 0 ∈ Ioo s t from hp)]
        simp only [G, ite_eq_left hp, Fin.cons_zero, Fin.cons_comp_succ]
      · simp only [timeGapChain, G, Fin.cons_zero, ite_eq_right hp]
    have hG : Measurable G := by
      rw [← hEq]
      exact ((measurable_timeGapChain β (n+1)).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).comp e.symm.measurable
    have hinner (u : ℝ) : (∫ w, G (u,w)) =
        (Ioo s t).indicator
          (fun v ↦ (v-s)^((1/2:ℝ)-1) * timeGapIntegral β (List.replicate n (1/2)) (t-v)) u := by
      by_cases hu : u ∈ Ioo s t
      · simp only [G, ite_eq_left hu, indicator_of_mem hu, integral_const_mul, (ih hu.2).2]
      · simp only [G, ite_eq_right hu, indicator_of_notMem hu, integral_zero]
    have hGI : Integrable G ((volume : Measure ℝ).prod volume) := by
      refine (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨ae_of_all _ ?_, ?_⟩
      · intro u
        by_cases hu : u ∈ Ioo s t
        · simpa only [G, ite_eq_left hu] using (ih hu.2).1.const_mul ((u-s)^((1/2:ℝ)-1))
        · simpa only [G, ite_eq_right hu, Pi.zero_def] using integrable_zero (α := Fin n → ℝ) ℝ volume
      · have hN (u : ℝ) (z : Fin n → ℝ) : 0 ≤ G (u,z) := by
          by_cases hu : u ∈ Ioo s t
          · dsimp only [G]
            rw [ite_eq_left hu]
            exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.1.le) _) (timeGapChain_nonneg _ _ _ _ _)
          · simp only [G, ite_eq_right hu, le_refl]
        change Integrable (fun u ↦ ∫ w, ‖G (u,w)‖)
        simp_rw [Real.norm_of_nonneg (hN _ _), hinner]
        exact (integrableOn_timeGapChainStep hβ n hst).integrable_indicator measurableSet_Ioo
    refine ⟨(he.integrable_comp_emb e.symm.measurableEmbedding).mp (hEq ▸ hGI), ?_⟩
    rw [← he.integral_comp']
    change integral _ (timeGapChain β (n+1) s t ∘ e.symm) = _
    rw [hEq, integral_prod G hGI]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Ioo, integral_timeGapChainStep β n hst]

end HalfSpaceKPZ
