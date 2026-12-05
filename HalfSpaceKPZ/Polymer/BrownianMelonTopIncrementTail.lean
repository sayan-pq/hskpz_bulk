module

public import HalfSpaceKPZ.Polymer.BrownianDysonTopIncrement
public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # A top increment bound for the actual native Brownian melon -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Ordered readout of the native melon at one time. -/
@[expose] def brownianMelonDriverTimeRow (n : ℕ) (t : ℝ≥0)
    (p : ℕ → C(ℝ≥0,ℝ)) (i : Fin (n+1)) : ℝ :=
  lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 n 0 i.rev.val (t:ℝ)

theorem measurable_brownianMelonDriverTimeRow (n : ℕ) (t : ℝ≥0) :
    Measurable (brownianMelonDriverTimeRow n t) := by
  apply Measurable.of_eval
  intro i
  exact ((((continuous_eval_const (t:ℝ)).comp (continuous_apply i.rev.val)).comp
    (continuous_lineEnsembleTropicalMelon 0 0 n)).measurable).comp measurable_brownianMelonDriverLines

/-- The explicit two-cut law on the original Brownian driver array,
with a Dyson transition after the coalescing entrance at the first cut. -/
theorem map_brownianMelonDriverLaw_twoTime_eq_compProd (n : ℕ)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) :
    brownianMelonDriverLaw.map (fun p ↦ (brownianMelonDriverTimeRow n s p,brownianMelonDriverTimeRow n t p)) =
      (brownianDysonOrderedEntranceLaw (n := n+1) hs : Measure _) ⊗ₘ
        brownianDysonKernel ((t:ℝ)-(s:ℝ)).toNNReal := by
  let V := Fin (n+1) → ℝ
  let T : Fin 2 → ℝ≥0 := ![s,t]
  let Δ := ((t:ℝ)-(s:ℝ)).toNNReal
  let ν : Measure V := brownianDysonOrderedEntranceLaw (n := n+1) hs
  let K : Kernel V V := brownianDysonKernel Δ
  let I (z : V × V) : Fin 2 → V := ![z.1,z.2]
  let J (z : Fin 2 → V) := (z 0,z 1)
  have mI : Measurable I := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have mJ : Measurable J := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hT : StrictMono T := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hst | contradiction
  have hPos (i : Fin 2) : 0 < T i := by
    fin_cases i
    · exact hs
    · exact hs.trans hst
  have hK : IsMarkovKernel K := isMarkovKernel_brownianDysonKernel
    (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)))
  have hν : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (brownianDysonOrderedEntranceLaw (n := n+1) hs : Measure V))
  have hGrid : (ν ⊗ₘ K).map I = brownianDysonPositiveGridMeasure (fun j ↦ (T j:ℝ)) := by
    apply measure_eq_brownianDysonPositiveGridMeasure_of_productTests n T hT (hPos 0)
    intro G hG
    let f (z : V × V) := G 0 z.1*G 1 z.2
    have mG : Measurable (fun x : Fin 2 → V ↦ ∏ i, G i (x i)) :=
      Finset.measurable_prod _ fun i _ ↦ (G i).measurable.comp (measurable_pi_apply i)
    have mF : Measurable f := ((G 0).measurable.comp measurable_fst).mul
      ((G 1).measurable.comp measurable_snd)
    have iF : Integrable f (ν ⊗ₘ K) := by
      apply Integrable.of_bound mF.aestronglyMeasurable 1
      exact ae_of_all _ fun z ↦ by
        change ‖G 0 z.1*G 1 z.2‖ ≤ 1
        rw [Real.norm_of_nonneg (mul_nonneg (hG 0 z.1).1 (hG 1 z.2).1)]
        have h := mul_le_mul_of_nonneg_right (hG 0 z.1).2 (hG 1 z.2).1
        rw [one_mul] at h
        exact h.trans (hG 1 z.2).2
    rw [integral_map mI.aemeasurable mG.aestronglyMeasurable]
    have hProd (z : V × V) : (∏ i : Fin 2, G i (I z i)) = f z :=
      Fin.prod_univ_two _
    change (∫ z, ∏ i, G i (I z i) ∂ν ⊗ₘ K) = _
    simp_rw [hProd]
    rw [Measure.integral_compProd iF]
    simp only [List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one]
    change (∫ x, ∫ y, G 0 x*G 1 y ∂K x ∂ν) =
      ∫ x, G 0 x * brownianDysonVisibleGridTest [(t,G 1)] s x ∂ν
    simp only [brownianDysonVisibleGridTest,ite_eq_left hst,mul_one,K,Δ,integral_const_mul]
    rfl
  let W (p : ℕ → C(ℝ≥0,ℝ)) (j : Fin 2) := brownianMelonDriverTimeRow n (T j) p
  have mW : Measurable W := Measurable.of_eval fun j ↦ measurable_brownianMelonDriverTimeRow n (T j)
  have h := brownianMelonDysonGridIdentity n 1 (fun j ↦ (T j:ℝ))
    (fun _ _ hij ↦ NNReal.coe_lt_coe.mpr (hT hij)) (fun j ↦ NNReal.coe_pos.mpr (hPos j))
  change brownianMelonDriverLaw.map W = brownianDysonPositiveGridMeasure (fun j ↦ (T j:ℝ)) at h
  rw [← hGrid] at h
  have hJ : J ∘ I = id := by funext z; rfl
  change brownianMelonDriverLaw.map (J ∘ W) = ν ⊗ₘ K
  rw [← Measure.map_map mJ mW,h,Measure.map_map mJ mI,hJ,Measure.map_id]

/-- On a diameter cap, the actual melon top increment has the
exponential low-tail estimate of its Dyson transition. -/
theorem measure_brownianMelonDriver_topIncrement_small_le (n : ℕ)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) {D : ℝ} (hD : 0 < D)
    (hScale : (n:ℝ)*((t:ℝ)-(s:ℝ)) ≤ 4*D^2) :
    let Δ := (t:ℝ)-(s:ℝ)
    let top := Fin.last n
    brownianMelonDriverLaw {p |
      brownianMelonDriverTimeRow n t p top-brownianMelonDriverTimeRow n t p 0 ≤ D ∧
      brownianMelonDriverTimeRow n t p top-brownianMelonDriverTimeRow n s p top ≤ (n:ℝ)*Δ/(8*D)} ≤
      ENNReal.ofReal (Real.exp (-((n:ℝ)^2*Δ/(16*D^2)))) := by
  intro Δ top
  let V := Fin (n+1) → ℝ
  let E : Set (V × V) := {z | z.2 top-z.2 0 ≤ D ∧ z.2 top-z.1 top ≤ (n:ℝ)*Δ/(8*D)}
  let ν : Measure V := brownianDysonOrderedEntranceLaw (n := n+1) hs
  let K : Kernel V V := brownianDysonKernel Δ.toNNReal
  let C := ENNReal.ofReal (Real.exp (-((n:ℝ)^2*Δ/(16*D^2))))
  have hν : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (brownianDysonOrderedEntranceLaw (n := n+1) hs : Measure V))
  have hΔ : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hΔ' : 0 < Δ.toNNReal := Real.toNNReal_pos.mpr hΔ
  have hReal : (Δ.toNNReal:ℝ) = Δ := Real.coe_toNNReal _ hΔ.le
  have hK : IsMarkovKernel K := isMarkovKernel_brownianDysonKernel hΔ'
  have mTop : Measurable (fun row : V ↦ row top) := measurable_pi_apply _
  have mBottom : Measurable (fun row : V ↦ row 0) := measurable_pi_apply _
  have mE : MeasurableSet E := (measurableSet_le ((mTop.comp measurable_snd).sub
    (mBottom.comp measurable_snd)) (measurable_const (a := D))).inter
    (measurableSet_le ((mTop.comp measurable_snd).sub (mTop.comp measurable_fst)) measurable_const)
  change brownianMelonDriverLaw ((fun p ↦ (brownianMelonDriverTimeRow n s p,
      brownianMelonDriverTimeRow n t p)) ⁻¹' E) ≤ C
  rw [← Measure.map_apply ((measurable_brownianMelonDriverTimeRow n s).prodMk
    (measurable_brownianMelonDriverTimeRow n t)) mE,map_brownianMelonDriverLaw_twoTime_eq_compProd n hs hst,
    Measure.compProd_apply mE]
  have hAE : ∀ᵐ x ∂ν, StrictMono x := ae_strictMono_brownianDysonOrderedEntranceLaw hs
  calc
    _ ≤ ∫⁻ _ : V, C ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hAE] with x hx
      change K x (Prod.mk x ⁻¹' E) ≤ C
      have hScale' : (n:ℝ)*(Δ.toNNReal:ℝ) ≤ 4*D^2 := by rwa [hReal]
      have h := brownianDysonKernel_topIncrement_small_le hΔ' hx hD hScale'
      rw [hReal] at h
      exact h
    _ = C := by rw [lintegral_const,measure_univ,mul_one]

end HalfSpaceKPZ.Polymer
