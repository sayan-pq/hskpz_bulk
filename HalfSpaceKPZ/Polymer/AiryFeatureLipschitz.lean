module

public import HalfSpaceKPZ.Polymer.AiryKernelFredholm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Lipschitz bounds for the Airy kernel feature on a lower-bounded ray -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem norm_sub_exp_neg_le {L x y : ℝ} (hx : L ≤ x) (hy : L ≤ y) :
    ‖exp (-x)-exp (-y)‖ ≤ exp (-L)*|x-y| := by
  wlog he : x ≤ y generalizing x y
  · rw [norm_sub_rev,abs_sub_comm]
    exact this hy hx (le_of_not_ge he)
  have hExp : exp (-y) ≤ exp (-x) := exp_le_exp.mpr (neg_le_neg he)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hExp),abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr he)]
  have h := add_one_le_exp (x-y)
  calc
    exp (-x)-exp (-y) = exp (-x)*(1-exp (x-y)) := by rw [mul_sub,mul_one,← exp_add]; ring_nf
    _ ≤ exp (-x)*(y-x) := mul_le_mul_of_nonneg_left (by linarith) (exp_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hx)) (sub_nonneg.mpr he)

private theorem airyContourIntegral_difference_le (x y : ℝ) :
    ‖(∫ v, airyIntegrand x v)-(∫ v, airyIntegrand y v)‖ ≤
      |x-y| * (∫ v : ℝ, ‖v*exp (-v^2)‖) := by
  let g (v : ℝ) := ‖v*exp (-v^2)‖
  have ig : Integrable g := by
    simpa only [neg_mul,one_mul,g] using (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).norm
  rw [← integral_sub (integrable_airyIntegrand x) (integrable_airyIntegrand y),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((integrable_airyIntegrand x).sub (integrable_airyIntegrand y)).norm (ig.const_mul _)
    (fun v ↦ ?_))
  have h := abs_cos_sub_cos_le ((1-x)*v-v^3/3) ((1-y)*v-v^3/3)
  unfold airyIntegrand
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (exp_nonneg _),Real.norm_eq_abs,
    norm_mul,Real.norm_of_nonneg (exp_nonneg (-v^2)),Real.norm_eq_abs]
  rw [show (1-x)*v-v^3/3-((1-y)*v-v^3/3) = (y-x)*v by ring,
    abs_mul,abs_sub_comm y x] at h
  exact (mul_le_mul_of_nonneg_left h (exp_nonneg _)).trans_eq (by ring)

private theorem norm_airyContourIntegral_le (x : ℝ) : ‖∫ v, airyIntegrand x v‖ ≤ √π := by
  have hI : Integrable (fun v : ℝ ↦ exp (-v^2)) := by
    simpa only [neg_mul,one_mul] using (integrable_exp_neg_mul_sq (b := 1) one_pos)
  have h := (norm_integral_le_integral_norm _).trans (integral_mono (integrable_airyIntegrand x).norm hI
    (fun v ↦ by
      unfold airyIntegrand
      rw [norm_mul,Real.norm_of_nonneg (exp_nonneg _),Real.norm_eq_abs]
      exact mul_le_of_le_one_right (exp_nonneg _) (abs_cos_le_one _)))
  simpa only [show (∫ v : ℝ, exp (-v^2)) = √π by
    simpa only [neg_mul,one_mul,div_one] using integral_gaussian (1:ℝ)] using h

/-- On any lower-bounded ray, Airy function differences are bounded by
an exponential in the lower bound times the spatial separation. -/
theorem exists_norm_airyAi_sub_le (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y u : ℝ,
    L ≤ x → L ≤ y → ‖airyAi (x+u)-airyAi (y+u)‖ ≤ C*|x-y| * exp (-u) := by
  let a := exp (1/3)/(2*π)
  let J := ∫ v : ℝ, ‖v*exp (-v^2)‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hJ : 0 ≤ J := integral_nonneg (fun _ ↦ norm_nonneg _)
  refine ⟨a*exp (-L)*(J+√π),by positivity,?_⟩
  intro x y u hx hy
  let I (z : ℝ) := ∫ v, airyIntegrand z v
  have hA (z : ℝ) : airyAi z = a*(exp (-z)*I z) := by
    unfold airyAi I a
    rw [sub_eq_add_neg,exp_add]
    ring
  rw [hA,hA,← mul_sub,norm_mul,Real.norm_of_nonneg ha]
  have hE := norm_sub_exp_neg_le (L := L+u) (x := x+u) (y := y+u) (by linarith) (by linarith)
  rw [add_sub_add_right_eq_sub] at hE
  have hm := airyContourIntegral_difference_le (x+u) (y+u)
  change ‖I (x+u)-I (y+u)‖ ≤ |x+u-(y+u)| * J at hm
  rw [add_sub_add_right_eq_sub] at hm
  have hX : exp (-(x+u)) ≤ exp (-(L+u)) := exp_le_exp.mpr (by linarith)
  have hY := norm_airyContourIntegral_le (y+u)
  change ‖I (y+u)‖ ≤ √π at hY
  rw [show a*exp (-L)*(J+√π)*|x-y| * exp (-u) =
    a*(exp (-L)*(J+√π)*|x-y| * exp (-u)) by ring]
  apply mul_le_mul_of_nonneg_left _ ha
  calc
    _ = ‖exp (-(x+u))*(I (x+u)-I (y+u)) +
        (exp (-(x+u))-exp (-(y+u)))*I (y+u)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ exp (-(L+u))*(|x-y| * J) + (exp (-(L+u))*|x-y|)*√π := by
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (exp_nonneg _)]
      exact add_le_add (mul_le_mul hX hm (norm_nonneg _) (exp_nonneg _))
        (mul_le_mul hE hY (norm_nonneg _) (by positivity))
    _ = _ := by rw [neg_add,exp_add]; ring

/-- The Airy Hilbert-space feature is Lipschitz on any lower-bounded ray. -/
theorem exists_norm_airyFeature_sub_le (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
    L ≤ x → L ≤ y → ‖airyFeature x-airyFeature y‖ ≤ C*|x-y| := by
  obtain ⟨C,hC,hA⟩ := exists_norm_airyAi_sub_le L
  refine ⟨C,hC,fun x y hx hy ↦ ?_⟩
  have hDiag : ‖airyFeature x-airyFeature y‖^2 =
      ∫ u in Ioi (0:ℝ), (airyAi (x+u)-airyAi (y+u))^2 := by
    rw [norm_sq_L2_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (airyFeature x) (airyFeature y),coeFn_airyFeature x,coeFn_airyFeature y] with u h hu hv
    simpa only [Pi.sub_apply,hu,hv] using congrArg (· ^ 2) h
  let g (u : ℝ) := (C*|x-y|)^2*exp (-2*u)
  have ig : Integrable g (volume.restrict (Ioi (0:ℝ))) :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
  have hBound (u : ℝ) : (airyAi (x+u)-airyAi (y+u))^2 ≤ g u := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hA x y u hx hy) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow,← exp_natCast_mul] at h
    simpa only [g,Nat.cast_ofNat,mul_neg,neg_mul] using h
  have hI : Integrable (fun u ↦ (airyAi (x+u)-airyAi (y+u))^2) (volume.restrict (Ioi (0:ℝ))) := by
    have hX : Continuous (fun u : ℝ ↦ airyAi (x+u)) := continuous_airyAi.comp (continuous_const.add continuous_id)
    have hY : Continuous (fun u : ℝ ↦ airyAi (y+u)) := continuous_airyAi.comp (continuous_const.add continuous_id)
    have hCont : Continuous (fun u ↦ (airyAi (x+u)-airyAi (y+u))^2) := (hX.sub hY).pow 2
    apply ig.mono' hCont.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hBound u
  have h := integral_mono hI ig hBound
  rw [← hDiag] at h
  have hG : (∫ u in Ioi (0:ℝ), g u) = (C*|x-y|)^2/2 := by
    unfold g
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
    norm_num
    ring
  rw [hG] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h.trans (by nlinarith [sq_nonneg (C*|x-y|)]))

end HalfSpaceKPZ.Polymer
