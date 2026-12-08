import AggarwalHuang.SemicircleComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The semicircle classical locations in Lemma 4.31
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

def semicircleRoot (x : ℝ) : ℝ := Real.sqrt (4-x^2)

def semicircleSurvival (x : ℝ) : ℝ := (∫ y in x..2, semicircleRoot y)/(2*Real.pi)

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]

private theorem semicircleRoot_continuous : Continuous semicircleRoot := by
  unfold semicircleRoot
  fun_prop

theorem semicircleSurvival_continuous : Continuous semicircleSurvival := by
  have heq : semicircleSurvival = fun x => -(∫ y in (2:ℝ)..x, semicircleRoot y)/(2*Real.pi) := by
    funext x
    unfold semicircleSurvival
    rw [intervalIntegral.integral_symm]
  rw [heq]
  exact ((intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => semicircleRoot_continuous.intervalIntegrable (μ := volume) a b) 2).neg).div_const _

theorem semicircleSurvival_two : semicircleSurvival 2 = 0 := by simp [semicircleSurvival]

theorem semicircleSurvival_neg_two : semicircleSurvival (-2) = 1 := by
  have hScale : (∫ x : ℝ in (-2:ℝ)..2, semicircleRoot x) =
      (2:ℝ) * ∫ x : ℝ in (-1:ℝ)..1, semicircleRoot (2*x) := by
    symm
    simpa only [mul_neg,mul_one,smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (a:=(-1:ℝ)) (b:=1) semicircleRoot 2)
  have hRoot (x : ℝ) : semicircleRoot (2*x) = 2*Real.sqrt (1-x^2) := by
    unfold semicircleRoot
    rw [show 4-(2*x)^2 = 4*(1-x^2) by ring,
      Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),sqrt_four]
  rw [semicircleSurvival,hScale]
  simp_rw [hRoot]
  rw [intervalIntegral.integral_const_mul,integral_sqrt_one_sub_sq]
  field_simp [Real.pi_ne_zero]

theorem semicircleSurvival_zero : semicircleSurvival 0 = 1/2 := by
  have hSym : (∫ x : ℝ in (-2:ℝ)..0, semicircleRoot x) =
      ∫ x : ℝ in 0..2, semicircleRoot x := by
    have h := intervalIntegral.integral_comp_sub_left
      (a := (0:ℝ)) (b := 2) semicircleRoot 0
    simpa [semicircleRoot] using h.symm
  have h := intervalIntegral.integral_add_adjacent_intervals
    (semicircleRoot_continuous.intervalIntegrable (μ := volume) (-2) 0)
    (semicircleRoot_continuous.intervalIntegrable (μ := volume) 0 2)
  rw [hSym] at h
  have hN := semicircleSurvival_neg_two
  unfold semicircleSurvival at hN ⊢
  rw [← h,← two_mul] at hN
  have hPi := Real.pi_pos
  field_simp at hN ⊢
  linarith

theorem semicircleSurvival_strictAnti : StrictAntiOn semicircleSurvival (Icc (-2) 2) := by
  intro x hx y hy hxy
  have hMid : (x+y)/2 ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have hRoot : 0 < semicircleRoot ((x+y)/2) := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (show (0:ℝ)<2-(x+y)/2 by linarith [hMid.2])
      (show (0:ℝ)<2+(x+y)/2 by linarith [hMid.1])]
  have hI : 0 < ∫ z in x..y, semicircleRoot z :=
    intervalIntegral.integral_pos hxy semicircleRoot_continuous.continuousOn
      (fun _ _ => Real.sqrt_nonneg _) ⟨(x+y)/2,⟨by linarith,by linarith⟩,hRoot⟩
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (semicircleRoot_continuous.intervalIntegrable (μ := volume) x y)
    (semicircleRoot_continuous.intervalIntegrable (μ := volume) y 2)
  unfold semicircleSurvival
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

theorem exists_unique_semicircleLocation {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    ∃! x : ℝ, x ∈ Icc (-2:ℝ) 2 ∧ semicircleSurvival x = q := by
  have hq' : q ∈ Icc (semicircleSurvival 2) (semicircleSurvival (-2)) := by
    rwa [semicircleSurvival_two,semicircleSurvival_neg_two]
  obtain ⟨x,hx,hT⟩ := intermediate_value_Icc' (by norm_num : (-2:ℝ) ≤ 2)
    semicircleSurvival_continuous.continuousOn hq'
  refine ⟨x,⟨hx,hT⟩,fun y hy => ?_⟩
  exact semicircleSurvival_strictAnti.injOn hy.1 hx (hy.2.trans hT.symm)

def semicircleLocation (q : ℝ) : ℝ :=
  if hq : q ∈ Icc (0:ℝ) 1 then (exists_unique_semicircleLocation hq).exists.choose else 0

theorem semicircleLocation_spec {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    semicircleLocation q ∈ Icc (-2:ℝ) 2 ∧ semicircleSurvival (semicircleLocation q) = q := by
  rw [semicircleLocation,dif_pos hq]
  exact (exists_unique_semicircleLocation hq).exists.choose_spec

theorem semicircleLocation_nonneg {q : ℝ} (hq : q ∈ Icc (0:ℝ) (1/2)) :
    0 ≤ semicircleLocation q := by
  have h := semicircleLocation_spec ⟨hq.1,hq.2.trans (by norm_num)⟩
  by_contra! hn
  have hA := semicircleSurvival_strictAnti h.1 (show (0:ℝ) ∈ Icc (-2:ℝ) 2 by norm_num) hn
  rw [semicircleSurvival_zero,h.2] at hA
  exact (not_lt_of_ge hq.2) hA

private theorem integral_sqrt_depth {d : ℝ} (_hd : 0 ≤ d) :
    (∫ w in (2-d)..2, Real.sqrt (2-w)) = (2/3:ℝ)*d^(3/2:ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left Real.sqrt 2,sub_self,sub_sub_cancel]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (by left; norm_num)]
  norm_num
  ring

private theorem semicircleSurvival_depth_bounds {d : ℝ} (hd : d ∈ Icc (0:ℝ) 2) :
    Real.sqrt 2/(3*Real.pi)*d^(3/2:ℝ) ≤ semicircleSurvival (2-d) ∧
      semicircleSurvival (2-d) ≤ 2/(3*Real.pi)*d^(3/2:ℝ) := by
  let g (x : ℝ) := Real.sqrt (2-x)
  have hG : Continuous g := Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hCmp (x : ℝ) (hx : x ∈ Icc (2-d) 2) :
      Real.sqrt 2*g x ≤ semicircleRoot x ∧ semicircleRoot x ≤ 2*g x := by
    have h0 : 0 ≤ x := by linarith [hx.1,hd.2]
    have h1 : 0 ≤ 2-x := sub_nonneg.mpr hx.2
    have hL := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 2+x by linarith) h1
    have hU := mul_le_mul_of_nonneg_left (show 2+x ≤ (4:ℝ) by linarith [hx.2]) h1
    constructor
    · dsimp only [g]
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · calc
        semicircleRoot x ≤ Real.sqrt (4*(2-x)) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2*g x := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),sqrt_four]
  have hG' := hG.intervalIntegrable (μ := volume) (2-d) 2
  have hF := semicircleRoot_continuous.intervalIntegrable (μ := volume) (2-d) 2
  have hb : 2-d ≤ 2 := by linarith [hd.1]
  have hL := intervalIntegral.integral_mono_on hb (hG'.const_mul (Real.sqrt 2)) hF
    (fun x hx => (hCmp x hx).1)
  have hU := intervalIntegral.integral_mono_on hb hF (hG'.const_mul 2)
    (fun x hx => (hCmp x hx).2)
  simp only [intervalIntegral.integral_const_mul,g,integral_sqrt_depth hd.1] at hL hU
  unfold semicircleSurvival
  have hπ : 0 < 2*Real.pi := by positivity
  constructor
  · apply (le_div_iff₀ hπ).mpr
    convert hL using 1
    field_simp [Real.pi_ne_zero]
  · apply (div_le_iff₀ hπ).mpr
    convert hU using 1
    field_simp [Real.pi_ne_zero]

/-- The edge scale bound of Lemma 4.31 with explicit positive constants. -/
theorem semicircleLocation_depth_bounds_near_edge {q : ℝ}
    (hq : q ∈ Icc (0:ℝ) (1/2)) :
    Real.sqrt 2/(3*Real.pi)*(2-semicircleLocation q)^(3/2:ℝ) ≤ q ∧
      q ≤ 2/(3*Real.pi)*(2-semicircleLocation q)^(3/2:ℝ) := by
  have h := semicircleLocation_spec ⟨hq.1,hq.2.trans (by norm_num)⟩
  have hd : 2-semicircleLocation q ∈ Icc (0:ℝ) 2 :=
    ⟨sub_nonneg.mpr h.1.2,by linarith [semicircleLocation_nonneg hq]⟩
  simpa only [sub_sub_cancel,h.2] using semicircleSurvival_depth_bounds hd

end

end AggarwalHuang
