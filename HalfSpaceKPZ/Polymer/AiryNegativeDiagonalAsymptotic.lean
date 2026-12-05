module

public import HalfSpaceKPZ.Polymer.AiryDiagonalLaplace
public import HalfSpaceKPZ.Polymer.AiryNegativeDiagonalBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The normalized Airy density far below the soft edge -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology RealInnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem airyDiagonal_nonneg (x : ℝ) : 0 ≤ airyKernel x x := by
  unfold airyKernel
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

private theorem airyDiagonal_le (x : ℝ) : airyKernel x x ≤ airyDiagonalBound x := by
  rw [airyKernel_eq_inner,real_inner_self_eq_norm_sq]
  exact norm_airyFeature_sq_le x

private theorem integral_sqrt_mul_exp_neg :
    (∫ u in Ioi (0:ℝ), sqrt u*exp (-u)) = sqrt π/2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 3/2) (r := 1)
    (by norm_num) one_pos
  simp_rw [show (3/2:ℝ)-1 = 1/2 by norm_num,← sqrt_eq_rpow,one_mul,div_one,one_rpow,
    show (3/2:ℝ) = 1/2+1 by norm_num,Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
    Gamma_one_half_eq] at h
  exact h.trans (by ring)

private theorem integral_exp_mul_airyKernel_negative_limit {c : ℝ}
    (hc : Tendsto (fun t : ℝ ↦ airyKernel (-t) (-t)/sqrt t) atTop (𝓝 c)) :
    Tendsto (fun s : ℝ ↦ s*sqrt s*(∫ x in Iic (0:ℝ), exp (s*x)*airyKernel x x))
      (𝓝[>] 0) (𝓝 (c*(sqrt π/2))) := by
  obtain ⟨_,b,_,hb,hB⟩ := exists_airyKernel_negative_diagonal_bounds
  let M := airyDiagonalBound (-1)
  have hM : 0 ≤ M := (airyDiagonal_nonneg _).trans (airyDiagonal_le _)
  let F (s u : ℝ) := sqrt s*airyKernel (-(u/s)) (-(u/s))*exp (-u)
  let G (u : ℝ) := (b*sqrt u+M)*exp (-u)
  have iG : IntegrableOn G (Ioi 0) := by
    have hu := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1/2) (b := 1)
      (by norm_num) (by norm_num) one_pos
    have hu' : IntegrableOn (fun u : ℝ ↦ sqrt u*exp (-u)) (Ioi 0) := by
      simpa only [← sqrt_eq_rpow,rpow_one,neg_mul,one_mul] using hu
    have he : IntegrableOn (fun u : ℝ ↦ exp (-u)) (Ioi 0) := by
      simpa only [neg_mul,one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    change Integrable (fun u : ℝ ↦ (b*sqrt u+M)*exp (-u)) (volume.restrict (Ioi 0))
    simp_rw [add_mul,mul_assoc]
    exact (hu'.const_mul b).add (he.const_mul M)
  have hF : Tendsto (fun s ↦ ∫ u in Ioi (0:ℝ), F s u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0:ℝ), c*(sqrt u*exp (-u)))) := by
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ iG ?_
    · apply Eventually.of_forall
      intro s
      have hD : Measurable (fun u : ℝ ↦ -(u/s)) := (measurable_id.div_const s).neg
      have hK := measurable_airyKernel.comp (hD.prodMk hD)
      exact (((measurable_const (a := sqrt s)).mul hK).mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with s hs hs1
      have hs : 0 < s := hs
      have hs1 : s < 1 := hs1
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro u hu
      have hu : 0 < u := hu
      have hS : sqrt s*sqrt (u/s) = sqrt u := by
        rw [← sqrt_mul hs.le,show s*(u/s) = u by field_simp]
      unfold F G
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) (airyDiagonal_nonneg _))
        (exp_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      by_cases hU : 1 ≤ u/s
      · calc
          _ ≤ sqrt s*(b*sqrt (u/s)) := mul_le_mul_of_nonneg_left (hB _ hU).2 (sqrt_nonneg _)
          _ = b*sqrt u := by rw [← mul_left_comm,hS]
          _ ≤ _ := le_add_of_nonneg_right hM
      · have hKu : airyKernel (-(u/s)) (-(u/s)) ≤ M := by
          refine (airyDiagonal_le _).trans ?_
          unfold M airyDiagonalBound
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (by linarith only [lt_of_not_ge hU])) (sq_nonneg _)) (by norm_num)
        exact ((mul_le_mul_of_nonneg_left hKu (sqrt_nonneg _)).trans
          (mul_le_of_le_one_left hM (by simpa only [sqrt_one] using sqrt_le_sqrt hs1.le))).trans
          (le_add_of_nonneg_left (mul_nonneg hb.le (sqrt_nonneg _)))
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro u hu
      have hu : 0 < u := hu
      have hU : Tendsto (fun s : ℝ ↦ u/s) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using
          (tendsto_inv_nhdsGT_zero.const_mul_atTop hu)
      have h := ((hc.comp hU).const_mul (sqrt u)).mul_const (exp (-u))
      have he : (sqrt u*c)*exp (-u) = c*(sqrt u*exp (-u)) := by ring
      rw [he] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : 0 < s := hs
      have hS : sqrt s*sqrt (u/s) = sqrt u := by
        rw [← sqrt_mul hs.le,show s*(u/s) = u by field_simp]
      unfold F
      simp only [Function.comp_apply]
      rw [← hS]
      field_simp [(sqrt_pos_of_pos (div_pos hu hs)).ne']
  rw [integral_const_mul,integral_sqrt_mul_exp_neg] at hF
  refine hF.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  let Q (x : ℝ) := exp (s*x)*airyKernel x x
  have he (u : ℝ) : F s u = sqrt s*Q (-(s⁻¹*u)) := by
    unfold F Q
    rw [show s * -(s⁻¹*u) = -u by field_simp]
    rw [div_eq_mul_inv,mul_comm u]
    ring
  simp_rw [he,integral_const_mul]
  have h := integral_comp_mul_left_Ioi (fun x : ℝ ↦ Q (-x)) 0 (inv_pos.mpr hs)
  simp only [mul_zero,inv_inv,smul_eq_mul,integral_comp_neg_Ioi,neg_zero] at h
  rw [h]
  ring

private theorem integral_exp_mul_airyKernel_positive_limit :
    Tendsto (fun s : ℝ ↦ s*sqrt s*(∫ x in Ioi (0:ℝ), exp (s*x)*airyKernel x x))
      (𝓝[>] 0) (𝓝 0) := by
  let M := ∫ x in Ioi (0:ℝ), exp x*airyKernel x x
  have iM : IntegrableOn (fun x : ℝ ↦ exp x*airyKernel x x) (Ioi (0:ℝ)) := by
    simpa only [one_mul] using (integral_exp_mul_airyKernel_diagonal one_pos).1.integrableOn
  have hZ : Tendsto (fun s : ℝ ↦ s*sqrt s*M) (𝓝[>] 0) (𝓝 0) := by
    have hC : Continuous (fun s : ℝ ↦ s*sqrt s*M) := by fun_prop
    simpa only [zero_mul] using (hC.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hZ
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 0 < s := hs
    exact mul_nonneg (mul_nonneg hs.le (sqrt_nonneg _))
      (integral_nonneg fun x ↦ mul_nonneg (exp_nonneg _) (airyDiagonal_nonneg _))
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with s hs hs1
    have hs : 0 < s := hs
    have hs1 : s < 1 := hs1
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs.le (sqrt_nonneg _))
    refine setIntegral_mono_on (integral_exp_mul_airyKernel_diagonal hs).1.integrableOn iM
      measurableSet_Ioi fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_of_le_one_left hx.le hs1.le))
      (airyDiagonal_nonneg _)

private theorem integral_exp_mul_airyKernel_full_limit :
    Tendsto (fun s : ℝ ↦ s*sqrt s*(∫ x : ℝ, exp (s*x)*airyKernel x x))
      (𝓝[>] 0) (𝓝 (1/(2*sqrt π))) := by
  have hC : Continuous (fun s : ℝ ↦ exp (s^3/12)/(2*sqrt π)) := by fun_prop
  have h := (hC.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [zero_pow (by decide : (3:ℕ) ≠ 0),zero_div,exp_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  rw [(integral_exp_mul_airyKernel_diagonal hs).2]
  have hS : sqrt s * sqrt (π/(s*(2*π)^2)) = 1/(2*sqrt π) := by
    rw [← sqrt_mul hs.le,show s*(π/(s*(2*π)^2)) = 1/(4*π) by field_simp [pi_ne_zero]; ring]
    rw [sqrt_div (by norm_num : (0:ℝ) ≤ 1),sqrt_one,sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [show sqrt (4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
  symm
  calc
    _ = exp (s^3/12)*(sqrt s*sqrt (π/(s*(2*π)^2))) := by
      linear_combination (sqrt s*exp (s^3/12)*sqrt (π/(s*(2*π)^2)))*(mul_inv_cancel₀ hs.ne')
    _ = _ := by rw [hS,one_div,div_eq_mul_inv]; rfl

/-- The square-root density of Airy points below the soft edge has exact
coefficient `1/π` in the canonical Fourier normalization. -/
theorem tendsto_airyKernel_negative_diagonal_div_sqrt :
    Tendsto (fun t : ℝ ↦ airyKernel (-t) (-t)/sqrt t) atTop (𝓝 (1/π)) := by
  obtain ⟨c,_,hc⟩ := exists_tendsto_airyKernel_negative_diagonal_div_sqrt
  have h := (integral_exp_mul_airyKernel_positive_limit.add
    (integral_exp_mul_airyKernel_negative_limit hc))
  rw [zero_add] at h
  have ht : Tendsto (fun s : ℝ ↦ s*sqrt s*(∫ x : ℝ, exp (s*x)*airyKernel x x))
      (𝓝[>] 0) (𝓝 (c*(sqrt π/2))) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← mul_add,← compl_Ioi,integral_add_compl measurableSet_Ioi
      (integral_exp_mul_airyKernel_diagonal hs).1]
  have hEq := tendsto_nhds_unique ht integral_exp_mul_airyKernel_full_limit
  have hS := sqrt_pos_of_pos pi_pos
  have hc' : c = 1/π := by
    field_simp at hEq ⊢
    rwa [sq_sqrt pi_pos.le] at hEq
  simpa only [hc'] using hc

end HalfSpaceKPZ.Polymer
