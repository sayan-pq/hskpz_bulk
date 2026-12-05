module

public import HalfSpaceKPZ.Polymer.ACQVerticalKernelLimit

/-! # Fredholm convergence of the straight-line square saddle kernel -/

public section

open Filter MeasureTheory Real Set
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- The real Gram form of the kernel built from the square Gamma factors on
the fixed vertical saddle lines. -/
@[expose] noncomputable def acqSquareVerticalKernel (κ : ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  ∫ r : ℝ, airyCrossoverWeight κ r*acqSquareContourAi κ N (x+r)*acqSquareContourAi κ N (y+r)

private theorem measurable_acqSquareVerticalKernel (κ : ℝ) (N : ℕ) :
    Measurable (Function.uncurry (acqSquareVerticalKernel κ N)) := by
  let f (q : ℝ × (ℝ × ℝ)) := airyCrossoverWeight κ q.1*
    acqSquareContourAi κ N (q.2.1+q.1)*acqSquareContourAi κ N (q.2.2+q.1)
  have mA := measurable_acqSquareContourAi κ N
  have mf : Measurable f := ((continuous_airyCrossoverWeight κ).measurable.comp measurable_fst).mul
      (mA.comp (measurable_snd.fst.add measurable_fst)) |>.mul (mA.comp (measurable_snd.snd.add measurable_fst))
  exact mf.stronglyMeasurable.integral_prod_left'.measurable

private theorem norm_weighted_squareContourProduct_le {κ C : ℝ} (hC : 0 ≤ C) (A : ℝ → ℝ)
    (hA : ∀ x, ‖A x‖ ≤ C*exp (-κ*x/4)) (x y r : ℝ) :
    ‖airyCrossoverWeight κ r*A (x+r)*A (y+r)‖ ≤
      (C^2*exp (-κ*(x+y)/4))*(airyCrossoverWeight κ r*exp (-(κ/2)*r)) := by
  have hW := airyCrossoverWeight_nonneg κ r
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hW,mul_assoc]
  calc
    _ ≤ airyCrossoverWeight κ r*(C*exp (-κ*(x+r)/4)*(C*exp (-κ*(y+r)/4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hA _) (hA _) (norm_nonneg _) (by positivity)) hW
    _ = _ := by
      have he : -κ*(x+r)/4+ -κ*(y+r)/4 = -κ*(x+y)/4+ -(κ/2)*r := by ring
      rw [mul_mul_mul_comm C,← exp_add,he,exp_add]
      ring

private theorem integrable_airyCrossoverHalfEnvelope {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun r : ℝ ↦ airyCrossoverWeight κ r*exp (-(κ/2)*r)) :=
  integrable_airyCrossoverWeight_mul_exp (half_pos hκ) (by linarith)

private theorem memLp_acqSquareVerticalFeature {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (x : ℝ) :
    MemLp (fun r ↦ sqrt (airyCrossoverWeight κ r)*acqSquareContourAi κ N (x+r)) 2 (volume : Measure ℝ) := by
  let C := κ/(2*π)*(∫ v : ℝ, ‖acqSquareLeftWeight (2*κ^3) N v‖)
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hκ.le (by positivity)) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hB := norm_acqSquareContourAi_le hκ N
  have mf : Measurable (fun r ↦ sqrt (airyCrossoverWeight κ r)*acqSquareContourAi κ N (x+r)) :=
    (continuous_sqrt.comp (continuous_airyCrossoverWeight κ)).measurable.mul
      ((measurable_acqSquareContourAi κ N).comp (measurable_const.add measurable_id))
  apply (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr
  refine (integrable_airyCrossoverHalfEnvelope hκ |>.const_mul (C^2*exp (-κ*(x+x)/4))).mono'
    (mf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
  rw [mul_pow,sq_sqrt (airyCrossoverWeight_nonneg _ _),pow_two,← mul_assoc]
  exact norm_weighted_squareContourProduct_le hC _ hB x x r

private noncomputable def acqSquareVerticalFeature {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (x : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) := (memLp_acqSquareVerticalFeature hκ N x).toLp _

private theorem acqSquareVerticalKernel_eq_inner {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (x y : ℝ) :
    acqSquareVerticalKernel κ N x y = ⟪acqSquareVerticalFeature hκ N x,acqSquareVerticalFeature hκ N y⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_acqSquareVerticalFeature hκ N x).coeFn_toLp,
    (memLp_acqSquareVerticalFeature hκ N y).coeFn_toLp] with r hx hy
  change acqSquareVerticalFeature hκ N x r = _ at hx
  change acqSquareVerticalFeature hκ N y r = _ at hy
  rw [Real.inner_apply,hx,hy]
  calc
    _ = (sqrt (airyCrossoverWeight κ r))^2*acqSquareContourAi κ N (x+r)*acqSquareContourAi κ N (y+r) := by
      rw [sq_sqrt (airyCrossoverWeight_nonneg κ r)]
    _ = _ := by ring

/-- The straight-line square kernel converges at every pair of observation
coordinates. -/
theorem tendsto_acqSquareVerticalKernel {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) :
    Tendsto (fun N ↦ acqSquareVerticalKernel κ N x y) atTop (𝓝 (airyCrossoverKernel κ x y)) := by
  obtain ⟨C,hC,hBound⟩ := eventually_norm_acqSquareContourAi_le hκ
  change Tendsto (fun N ↦ ∫ r : ℝ, airyCrossoverWeight κ r*acqSquareContourAi κ N (x+r)*acqSquareContourAi κ N (y+r))
    atTop (𝓝 (∫ r : ℝ, airyCrossoverWeight κ r*airyAi (x+r)*airyAi (y+r)))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun r ↦ (C^2*exp (-κ*(x+y)/4))*(airyCrossoverWeight κ r*exp (-(κ/2)*r)))
  · exact Eventually.of_forall fun N ↦ by
      have mA := measurable_acqSquareContourAi κ N
      exact (((continuous_airyCrossoverWeight κ).measurable.mul
        (mA.comp (measurable_const.add measurable_id))).mul
        (mA.comp (measurable_const.add measurable_id))).aestronglyMeasurable
  · exact hBound.mono fun _ hN ↦ ae_of_all _ fun r ↦ norm_weighted_squareContourProduct_le hC _ hN x y r
  · exact (integrable_airyCrossoverHalfEnvelope hκ).const_mul _
  · exact ae_of_all _ fun r ↦ ((tendsto_acqSquareContourAi hκ (x+r)).const_mul (airyCrossoverWeight κ r)).mul
      (tendsto_acqSquareContourAi hκ (y+r))

private theorem exists_acqSquareVerticalFeature_diagonal {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    ∃ g : ℝ → ℝ, Integrable g (volume.restrict (Ioi s)) ∧ (∀ x, 0 ≤ g x) ∧
      ∀ᶠ N in atTop, ∀ x, ‖acqSquareVerticalFeature hκ N x‖^2 ≤ g x := by
  obtain ⟨C,hC,hBound⟩ := eventually_norm_acqSquareContourAi_le hκ
  let V := ∫ r : ℝ, airyCrossoverWeight κ r*exp (-(κ/2)*r)
  let g (x : ℝ) := C^2*V*exp (-(κ/2)*x)
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ mul_nonneg (airyCrossoverWeight_nonneg _ _) (exp_nonneg _)
  refine ⟨g,(integrableOn_exp_mul_Ioi (a := -(κ/2)) (by linarith) s).const_mul _,fun _ ↦ by positivity,?_⟩
  filter_upwards [hBound] with N hN x
  rw [← real_inner_self_eq_norm_sq,← acqSquareVerticalKernel_eq_inner hκ]
  have hh := (Real.le_norm_self _).trans ((norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((integrable_airyCrossoverHalfEnvelope hκ).const_mul (C^2*exp (-κ*(x+x)/4)))
      (ae_of_all _ fun r ↦ norm_weighted_squareContourProduct_le hC _ hN x x r)))
  rw [integral_const_mul] at hh
  change _ ≤ (C^2*exp (-κ*(x+x)/4))*V at hh
  refine hh.trans_eq ?_
  rw [show -κ*(x+x)/4 = -(κ/2)*x by ring]
  ring

/-- A common Poisson-series bound for each right-saddle coefficient. -/
theorem exists_bound_acqSquareVerticalFredholmTerm {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N in atTop, ∀ k : ℕ,
      ‖fredholmTerm (volume.restrict (Ioi s)) (acqSquareVerticalKernel κ N) k‖ ≤ M^k/k.factorial := by
  obtain ⟨g,hg,hg₀,hBound⟩ := exists_acqSquareVerticalFeature_diagonal hκ s
  refine ⟨∫ x, g x ∂(volume.restrict (Ioi s)),integral_nonneg hg₀,?_⟩
  filter_upwards [hBound] with N hN k
  have he : acqSquareVerticalKernel κ N =
      fun x y ↦ ⟪acqSquareVerticalFeature hκ N x,acqSquareVerticalFeature hκ N y⟫_ℝ :=
    funext fun x ↦ funext (acqSquareVerticalKernel_eq_inner hκ N x)
  have hm := measurable_acqSquareVerticalKernel κ N
  rw [he] at hm ⊢
  exact norm_fredholmTerm_le_of_gram _ _ hm hg hN k

/-- The full Fredholm series of the straight-line square kernels converges
to the real crossover Fredholm series at every fixed cutoff. -/
theorem tendsto_acqSquareVerticalFredholm {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    Tendsto (fun N ↦ gramFredholmDet (volume.restrict (Ioi s)) (acqSquareVerticalKernel κ N)) atTop
      (𝓝 (gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ))) := by
  obtain ⟨g,hg,_,hBound⟩ := exists_acqSquareVerticalFeature_diagonal hκ s
  let μ := volume.restrict (Ioi s)
  have he (N : ℕ) : acqSquareVerticalKernel κ N =
      fun x y ↦ ⟪acqSquareVerticalFeature hκ N x,acqSquareVerticalFeature hκ N y⟫_ℝ :=
    funext fun x ↦ funext (acqSquareVerticalKernel_eq_inner hκ N x)
  simp_rw [he]
  refine tendsto_gramFredholmDet_of_gram_kernels μ (u := acqSquareVerticalFeature hκ) ?_ ?_ hg hBound
  · exact Eventually.of_forall fun N ↦ by
      have hm := measurable_acqSquareVerticalKernel κ N
      rw [he N] at hm
      exact hm
  · exact fun x y ↦ (tendsto_acqSquareVerticalKernel hκ x y).congr (fun N ↦ acqSquareVerticalKernel_eq_inner hκ N x y)

end HalfSpaceKPZ.Polymer
