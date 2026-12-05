module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform Laplace concentration with a perturbed energy -/

noncomputable section
public section

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace HalfSpaceKPZ

set_option maxHeartbeats 750000 in
/-- A uniform gap outside the minimum and an integrable exponential
majorant imply exponential concentration for small positive times. -/
theorem exists_laplaceConcentration_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [ProperSpace W]
    [MeasureSpace W] [BorelSpace W] [Measure.IsOpenPosMeasure (volume : Measure W)]
    [IsFiniteMeasureOnCompacts (volume : Measure W)]
    (E : V → W → ℝ) (hContinuous : Continuous (fun p : V × W ↦ E p.1 p.2))
    (hIntegrable : ∀ {b : ℝ}, 0 < b → Integrable (fun p ↦ exp (-b*E 0 p)))
    (hPerturb : ∀ (δ : V) {η : ℝ}, 0 ≤ η → ‖δ‖ ≤ η → ∀ p, exp (-η)*E 0 p ≤ E δ p)
    {ε g : ℝ} (hg : 0 < g) (hGap : ∀ p, ε ≤ ‖p‖ → E 0 0+g ≤ E 0 p) :
    ∃ η C κ : ℝ, 0 < η ∧ 0 < C ∧ 0 < κ ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → ∀ δ : V, ‖δ‖ ≤ η →
        let w (p : W) := exp (-(E δ p)/t)
        Integrable w ∧ 0 < (∫ p, w p) ∧
          (∫ p in {p : W | ε ≤ ‖p‖}, w p)/(∫ p, w p) ≤ C*exp (-κ/t) := by
  let u := E 0 0+g/4
  let v := E 0 0+g/2
  let κ := v-u
  have hvu : 0 < κ := by dsimp [κ,u,v]; linarith
  have hBelow : ∀ᶠ a : ℝ in 𝓝 0, v < exp (-a)*(E 0 0+g) := by
    have hc : Continuous (fun a : ℝ ↦ exp (-a)*(E 0 0+g)) := by fun_prop
    apply (isOpen_lt continuous_const hc).mem_nhds
    change v < exp (-(0:ℝ))*(E 0 0+g)
    simp only [neg_zero,exp_zero,one_mul,v]
    linarith
  obtain ⟨r,hr,hLow⟩ := Metric.mem_nhds_iff.mp hBelow
  have hAbove : ∀ᶠ q : V × W in 𝓝 0, E q.1 q.2 < u := by
    apply (isOpen_lt hContinuous continuous_const).mem_nhds
    change E 0 0 < u
    dsimp [u]
    linarith
  obtain ⟨s,hs,hHigh⟩ := Metric.mem_nhds_iff.mp hAbove
  let η := min r s/2
  have hη : 0 < η := half_pos (lt_min hr hs)
  have hηr : η < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hηs : η < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hL : v ≤ exp (-η)*(E 0 0+g) := (hLow (show η ∈ ball (0:ℝ) r by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη]
    exact hηr)).le
  let B := ball (0:W) (s/2)
  have mB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < (volume : Measure W).real B := by
    have hp : (volume : Measure W) B ≠ 0 := (Metric.measure_ball_pos _ _ (half_pos hs)).ne'
    have hf : (volume : Measure W) B ≠ ⊤ := measure_ball_lt_top.ne
    exact ENNReal.toReal_pos hp hf
  let c := exp (-η)
  let F (p : W) := exp (-c*E 0 p)
  have hF : Integrable F := hIntegrable (exp_pos _)
  have hFpos : 0 < ∫ p, F p := by
    rw [integral_pos_iff_support_of_nonneg (fun p ↦ (exp_pos _).le) hF]
    have hSupp : Function.support F = univ := by
      exact eq_univ_of_forall fun p ↦ (exp_pos _).ne'
    rw [hSupp]
    exact (Metric.measure_ball_pos (volume : Measure W) 0 (half_pos hs)).trans_le
      (measure_mono (subset_univ B))
  let C := (∫ p, F p)*exp v / (volume : Measure W).real B
  have hC : 0 < C := div_pos (mul_pos hFpos (exp_pos _)) hBpos
  refine ⟨η,C,κ,hη,hC,hvu,?_⟩
  intro t ht δ hδ
  let w (p : W) := exp (-(E δ p)/t)
  let A : Set W := {p | ε ≤ ‖p‖}
  have mA : MeasurableSet A := measurableSet_le measurable_const continuous_norm.measurable
  have hBounds (p : W) : c*E 0 p ≤ E δ p :=
    hPerturb δ hη.le hδ p
  have hw (p : W) : 0 ≤ w p := (exp_pos _).le
  have hwi : Integrable w := by
    apply (hIntegrable (div_pos (exp_pos (-η)) ht.1)).mono'
    · exact (continuous_exp.comp ((hContinuous.comp
        (continuous_const.prodMk continuous_id)).neg.div_const t)).aestronglyMeasurable
    · refine ae_of_all _ fun p ↦ ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (hw p)]
      change exp (-(E δ p)/t) ≤ exp (-(c/t)*E 0 p)
      apply exp_le_exp.mpr
      rw [show -(c/t)*E 0 p = -(c*E 0 p)/t by ring]
      exact div_le_div_of_nonneg_right (neg_le_neg (hBounds p)) ht.1.le
  have hNear (p : W) (hp : p ∈ B) : exp (-u/t) ≤ w p := by
    have hp' : ‖p‖ < s := (show ‖p‖ < s/2 by simpa only [B,mem_ball,dist_zero_right] using hp).trans (half_lt_self hs)
    have hball : (δ,p) ∈ ball (0:V × W) s := by
      rw [mem_ball,dist_zero_right,Prod.norm_def]
      exact max_lt (hδ.trans_lt hηs) hp'
    have hpE : E δ p < u := hHigh hball
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hpE.le) ht.1.le)
  have hDenom : (volume : Measure W).real B*exp (-u/t) ≤ ∫ p, w p := by
    have hFin : (volume : Measure W) B ≠ ⊤ := measure_ball_lt_top.ne
    have hConst : IntegrableOn (fun _ : W ↦ exp (-u/t)) B := integrableOn_const hFin (by finiteness)
    calc
      _ = ∫ p in B, exp (-u/t) := by simp only [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ p in B, w p := setIntegral_mono_on hConst hwi.integrableOn mB hNear
      _ ≤ _ := setIntegral_le_integral hwi (ae_of_all _ hw)
  have hDenomPos : 0 < ∫ p, w p := (mul_pos hBpos (exp_pos _)).trans_le hDenom
  have hTail (p : W) (hp : p ∈ A) : w p ≤ exp (-v*(1/t-1))*F p := by
    have hG : v ≤ E δ p := hL.trans <|
      (mul_le_mul_of_nonneg_left (hGap p hp) (exp_pos _).le).trans (hBounds p)
    have hInv : 0 ≤ 1/t-1 := sub_nonneg.mpr ((le_div_iff₀ ht.1).mpr (by simpa using ht.2.le))
    change exp (-(E δ p)/t) ≤ exp (-v*(1/t-1))*exp (-c*E 0 p)
    rw [← exp_add]
    apply exp_le_exp.mpr
    rw [show -(E δ p)/t =
      -(E δ p)*(1/t-1)-E δ p by ring]
    nlinarith only [mul_le_mul_of_nonneg_right hG hInv,hBounds p]
  have hNum : (∫ p in A, w p) ≤ exp (-v*(1/t-1))*∫ p, F p := by
    calc
      _ ≤ ∫ p in A, exp (-v*(1/t-1))*F p := setIntegral_mono_on hwi.integrableOn
        (hF.const_mul _).integrableOn mA hTail
      _ ≤ ∫ p, exp (-v*(1/t-1))*F p := setIntegral_le_integral (hF.const_mul _)
        (ae_of_all _ fun p ↦ (mul_pos (exp_pos _) (exp_pos _)).le)
      _ = _ := integral_const_mul _ _
  refine ⟨hwi,hDenomPos,?_⟩
  have hCden : 0 < (volume : Measure W).real B*exp (-u/t) := mul_pos hBpos (exp_pos _)
  calc
    _ ≤ (exp (-v*(1/t-1))*∫ p, F p)/((volume : Measure W).real B*exp (-u/t)) :=
      div_le_div₀ (mul_pos (exp_pos _) hFpos).le hNum hCden hDenom
    _ = C*(exp (-v/t)/exp (-u/t)) := by
      rw [show -v*(1/t-1) = v+(-v/t) by ring,exp_add]
      unfold C
      field_simp
    _ = _ := by
      rw [show exp (-v/t)/exp (-u/t) = exp (-κ/t) by
        rw [← exp_sub]
        congr 1
        dsimp [κ]
        ring]

end HalfSpaceKPZ
