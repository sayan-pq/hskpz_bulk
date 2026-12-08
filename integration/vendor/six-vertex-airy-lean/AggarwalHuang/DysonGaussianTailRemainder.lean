import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A scale-uniform integrable majorant for the outer descent tails
-/

namespace AggarwalHuang

open Set MeasureTheory Real

noncomputable section

/-- The linear derivative prefactor is absorbed into the Gaussian
vertical loss uniformly over the matrix size. -/
theorem gaussian_descent_tail_prefactor_le {N a : ℝ} (hN : 1≤N) (ha : (1/8:ℝ)≤a) :
    N*(a+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2)) ≤
      808*N*Real.exp (-(N/800)*(a-1/8)) := by
  let s := a-1/8
  have hNP : 0<N := zero_lt_one.trans_le hN
  have hs : 0≤s := sub_nonneg.mpr ha
  have hNS := mul_le_mul_of_nonneg_right hN hs
  have hExp := Real.add_one_le_exp (N*s/800)
  have hE1 : 1≤Real.exp (N*s/800) := Real.one_le_exp (by positivity)
  have hPref : a+7≤808*Real.exp (N*s/800) := by
    have h1 := mul_le_mul_of_nonneg_left hExp (by norm_num : (0:ℝ)≤800)
    have h2 := mul_le_mul_of_nonneg_left hE1 (by norm_num : (0:ℝ)≤8)
    unfold s at h1 h2 hNS ⊢
    nlinarith only [h1,h2,hNS]
  have hDelta : s/8≤a^2-(1/8:ℝ)^2 := by
    have h := mul_nonneg hs (show 0≤a by linarith only [ha])
    unfold s at *
    nlinarith only [h]
  calc
    _ ≤ (N*(808*Real.exp (N*s/800)))*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPref hNP.le) (Real.exp_nonneg _)
    _ = 808*N*Real.exp (N*s/800-(N/50)*(a^2-(1/8:ℝ)^2)) := by
      conv_rhs => rw [sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hDelta hNP.le
      unfold s at *
      nlinarith only [h]

/-- Each vertical tail has a size-independent integral bound, including
its phase derivative prefactor. -/
theorem integrableOn_gaussian_descent_tail_prefactor {N : ℝ} (hN : 1≤N) :
    let f (a : ℝ) := N*(a+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2))
    IntegrableOn f (Ioi (1/8:ℝ)) ∧ (∫ a in Ioi (1/8:ℝ), f a)≤646400 := by
  intro f
  let k := N/800
  let B (a : ℝ) := 808*N*Real.exp (-k*(a-1/8))
  have hN' : 0<N := zero_lt_one.trans_le hN
  have hk : 0<k := by unfold k; positivity
  have hB (a : ℝ) : B a=(808*N*Real.exp (k/8))*Real.exp (-k*a) := by
    unfold B
    rw [show -k*(a-1/8)=k/8+-k*a by ring,Real.exp_add]
    ring
  have hBI : IntegrableOn B (Ioi (1/8:ℝ)) := by
    rw [funext hB]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) (1/8)).const_mul _
  have hBound (a : ℝ) (ha : a∈Ioi (1/8:ℝ)) : ‖f a‖≤B a := by
    have hf0 : 0≤f a := by
      unfold f
      exact mul_nonneg (mul_nonneg hN'.le (by linarith only [show (1/8:ℝ)<a from ha])) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hf0]
    exact gaussian_descent_tail_prefactor_le hN ha.le
  have hFI : IntegrableOn f (Ioi (1/8:ℝ)) :=
    hBI.mono' (by unfold f; exact Continuous.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono hBound)
  refine ⟨hFI,(setIntegral_mono_on hFI hBI measurableSet_Ioi (fun a ha =>
    (le_abs_self (f a)).trans (by simpa only [Real.norm_eq_abs] using hBound a ha))).trans ?_⟩
  have hInt : (∫ a in Ioi (1/8:ℝ), B a)=646400 := by
    rw [funext hB,integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hk)]
    have hProd : Real.exp (k/8)*Real.exp (-k*(1/8))=1 := by
      rw [← Real.exp_add,show k/8+-k*(1/8)=0 by ring,Real.exp_zero]
    have hKE : k≠0 := hk.ne'
    unfold k at *
    field_simp [hN'.ne'] at hProd ⊢
    nlinarith only [hProd]
  exact hInt.le

end
end AggarwalHuang
