import AggarwalHuang.NativeReflectedPairLinearOnOpen

/-! # Exact original-color and coupled color differences on true source-free native images -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

private def sourceFreeLeft {n : ℕ} (x : Fin n → ℝ) (c : ℝ) : Set ℂ :=
  {z : ℂ | (∀ i,z ≠ (x i:ℂ)) ∧ z.re<c}

private theorem sourceFreeLeft_open {n : ℕ} (x : Fin n → ℝ) (c : ℝ) : IsOpen (sourceFreeLeft x c) := by
  change IsOpen ({z : ℂ | ∀ i, z ≠ (x i : ℂ)} ∩ {z : ℂ | z.re < c})
  refine IsOpen.inter ?_ (isOpen_lt (g := fun _ : ℂ => c) Complex.continuous_re continuous_const)
  simpa only [Set.iInter_setOf,id_eq] using isOpen_iInter_of_finite (fun i : Fin n =>
    isOpen_ne_fun continuous_id (continuous_const : Continuous (fun _ : ℂ => (x i:ℂ))))

private theorem sourceFreeLeft_count_diff {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E c : ℝ) :
    DifferentiableOn ℂ (fun z => I*dysonVerticalCountKernel x t E c z) (sourceFreeLeft x c) := by
  have hNZ : ∀ z ∈ sourceFreeLeft x c,gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z ≠ 0 :=
    fun z hz => gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E z hz.1
  exact ((((differentiable_gaussianInverseHeatIntegrand _ _ _).differentiableOn.inv hNZ).mul
    ((differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E c).mono
      (fun _ hz => hz.2))).const_mul I)

private theorem sourceFreeLeft_gradient_diff {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) :
    DifferentiableOn ℂ (finiteDysonPhaseGradient x t E) (sourceFreeLeft x c) := by
  apply DifferentiableOn.add
  · exact ((differentiable_id.sub_const (E:ℂ)).div_const (t:ℂ)).differentiableOn
  · apply DifferentiableOn.fun_sum
    intro i _ z hz
    exact ((differentiableAt_id.sub_const (x i:ℂ)).inv (sub_ne_zero.mpr (hz.1 i))).differentiableWithinAt

private theorem sourceFreeLeft_conjugate_image {n : ℕ} (x : Fin n → ℝ) (c : ℝ) {a b : ℝ}
    (U : DysonContourArc a b) (hU : U.path '' Icc a b ⊆ sourceFreeLeft x c) :
    U.conjugate.path '' Icc a b ⊆ sourceFreeLeft x c := by
  rintro z ⟨q,hq,rfl⟩
  have h := hU (mem_image_of_mem _ hq)
  refine ⟨?_,h.2⟩
  intro i he
  apply h.1 i
  simpa only [DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using congrArg conj he

theorem dyson_exterior_count_pair_sub {n : ℕ} (x : Fin n → ℝ) {t a b c d : ℝ}
    (ht : 0 < t) (E₁ E₂ C : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hU : ∀ z ∈ U.path '' Icc a b,(∀ i,z ≠ (x i:ℂ)) ∧ z.re<C)
    (hV : ∀ z ∈ V.path '' Icc c d,(∀ i,z ≠ (x i:ℂ)) ∧ z.re<C) :
    nativeReflectedDividedDifferencePair U V (fun z =>
      I*dysonVerticalCountKernel x t E₁ C z-I*dysonVerticalCountKernel x t E₂ C z)=
      nativeReflectedDividedDifferencePair U V (fun z => I*dysonVerticalCountKernel x t E₁ C z)-
      nativeReflectedDividedDifferencePair U V (fun z => I*dysonVerticalCountKernel x t E₂ C z) := by
  exact nativeReflectedDividedDifferencePair_sub_on_open hab hcd U V (sourceFreeLeft_open x C)
    (sourceFreeLeft_count_diff x ht E₁ C) (sourceFreeLeft_count_diff x ht E₂ C)
    hU hV (sourceFreeLeft_conjugate_image x C U hU) (sourceFreeLeft_conjugate_image x C V hV)

theorem dyson_exterior_count_difference_pair_swap {n : ℕ} (x : Fin n → ℝ) {t a b c d : ℝ}
    (ht : 0 < t) (E₁ E₂ C : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hU : ∀ z ∈ U.path '' Icc a b,(∀ i,z ≠ (x i:ℂ)) ∧ z.re<C)
    (hV : ∀ z ∈ V.path '' Icc c d,(∀ i,z ≠ (x i:ℂ)) ∧ z.re<C) :
    nativeReflectedDividedDifferencePair U V (fun z =>
      I*dysonVerticalCountKernel x t E₁ C z-I*dysonVerticalCountKernel x t E₂ C z)=
      nativeReflectedDividedDifferencePair V U (fun z =>
        I*dysonVerticalCountKernel x t E₁ C z-I*dysonVerticalCountKernel x t E₂ C z) := by
  exact nativeReflectedDividedDifferencePair_swap_on_open hab hcd U V (sourceFreeLeft_open x C)
    ((sourceFreeLeft_count_diff x ht E₁ C).sub (sourceFreeLeft_count_diff x ht E₂ C))
    hU hV (sourceFreeLeft_conjugate_image x C U hU) (sourceFreeLeft_conjugate_image x C V hV)

theorem dyson_exterior_count_pair_sub_coupled {n : ℕ} (x : Fin n → ℝ) {t a b c d : ℝ}
    (ht : 0 < t) (E₁ E₂ C : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hU : ∀ z ∈ U.path '' Icc a b,(∀ i,z ≠ (x i:ℂ)) ∧ z.re<C)
    (hV : ∀ z ∈ V.path '' Icc c d,(∀ i,z ≠ (x i:ℂ)) ∧ z.re<C) :
    nativeReflectedDividedDifferencePair U V (fun z =>
      I*dysonVerticalCountKernel x t E₁ C z-I*dysonVerticalCountKernel x t E₂ C z)=
      nativeReflectedDividedDifferencePair U V (fun z => I*dysonVerticalCountKernel x t E₁ C z-
        (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E₁ z)-
      nativeReflectedDividedDifferencePair U V (fun z => I*dysonVerticalCountKernel x t E₂ C z-
        (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E₂ z) := by
  let F := fun E z => I*dysonVerticalCountKernel x t E C z-(2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z
  have hDiff (E : ℝ) : DifferentiableOn ℂ (F E) (sourceFreeLeft x C) :=
    (sourceFreeLeft_count_diff x ht E C).sub ((sourceFreeLeft_gradient_diff x t E C).const_mul (2*Real.pi*I))
  have h := nativeReflectedDividedDifferencePair_sub_on_open hab hcd U V (sourceFreeLeft_open x C)
    (hDiff E₁) (hDiff E₂) hU hV (sourceFreeLeft_conjugate_image x C U hU) (sourceFreeLeft_conjugate_image x C V hV)
  have hEq : (fun z => F E₁ z-F E₂ z)=(fun z =>
      (I*dysonVerticalCountKernel x t E₁ C z-I*dysonVerticalCountKernel x t E₂ C z)-
        (2*Real.pi*I:ℂ)*((E₂:ℂ)-(E₁:ℂ))/(t:ℂ)) := by
    funext z
    dsimp only [F,finiteDysonPhaseGradient]
    ring
  rw [hEq,nativeReflectedDividedDifferencePair_sub_const] at h
  exact h

end
end AggarwalHuang
