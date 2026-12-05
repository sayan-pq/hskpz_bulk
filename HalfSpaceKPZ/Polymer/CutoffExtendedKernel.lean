module

public import HalfSpaceKPZ.Polymer.CutoffPropagation

/-! # Cutoff limits of the assembled extended kernel -/

noncomputable section

public section

open Filter MeasureTheory Set Matrix
open scoped Topology

namespace HalfSpaceKPZ.Polymer

section Envelope

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (A : ℕ → Set X) (mA : ∀ n, MeasurableSet (A n)) (hA : ∀ x, ∀ᶠ n in atTop, x ∈ A n)
  (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hI : Integrable (fun x ↦ w x*w x) μ)

include mA hA hw hI in
private theorem endpoint_restrict_estimates (u : X → ℝ) (mu : Measurable u)
    (U : ℝ) (hU : 0 ≤ U) (hu : ∀ x, ‖u x‖ ≤ U*w x)
    (Wn : ℕ → X → X → ℝ) (W : X → X → ℝ)
    (mWn : ∀ n, Measurable (Function.uncurry (Wn n)))
    (D : ℝ) (hD : 0 ≤ D) (hW : ∀ n x y, ‖Wn n x y‖ ≤ D*w x*w y)
    (tW : ∀ x y, Tendsto (fun n ↦ Wn n x y) atTop (𝓝 (W x y))) :
    let Fn (n : ℕ) (x : X) := u x + ∫ z in A n, Wn n x z * u z ∂μ
    let F (x : X) := u x + ∫ z, W x z * u z ∂μ
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ n x, ‖Fn n x‖ ≤ E*w x) ∧ (∀ n, Measurable (Fn n)) ∧
      ∀ x, Tendsto (fun n ↦ Fn n x) atTop (𝓝 (F x)) := by
  intro Fn F
  let I := ∫ z, w z*w z ∂μ
  have hI₀ : 0 ≤ I := integral_nonneg (fun z ↦ mul_nonneg (hw z) (hw z))
  let E := U+D*U*I
  have hE : 0 ≤ E := by positivity
  have hPt (n : ℕ) (x z : X) : ‖Wn n x z*u z‖ ≤ (D*U*w x)*(w z*w z) := by
    rw [norm_mul]
    calc
      _ ≤ (D*w x*w z)*(U*w z) :=
        mul_le_mul (hW n x z) (hu z) (norm_nonneg _) (mul_nonneg (mul_nonneg hD (hw x)) (hw z))
      _ = _ := by ring
  refine ⟨E,hE,?_,?_,?_⟩
  · intro n x
    let e (z : X) := (D*U*w x)*(w z*w z)
    have heI : Integrable e μ := hI.const_mul _
    have he₀ (z : X) : 0 ≤ e z := mul_nonneg (mul_nonneg (mul_nonneg hD hU) (hw x)) (mul_nonneg (hw z) (hw z))
    have hB : ‖∫ z in A n, Wn n x z*u z ∂μ‖ ≤ (D*U*w x)*I := by
      calc
        _ ≤ ∫ z in A n, e z ∂μ :=
          norm_integral_le_of_norm_le heI.restrict (Eventually.of_forall (hPt n x))
        _ ≤ ∫ z, e z ∂μ :=
          integral_mono_measure Measure.restrict_le_self (Eventually.of_forall he₀) heI
        _ = _ := integral_const_mul _ _
    change ‖u x + ∫ z in A n, Wn n x z*u z ∂μ‖ ≤ _
    exact ((norm_add_le _ _).trans (add_le_add (hu x) hB)).trans_eq (by dsimp [E]; ring)
  · intro n
    exact mu.add (((mWn n).mul (mu.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable)
  · intro x
    refine tendsto_const_nhds.add (tendsto_integral_restrict_of_dominated μ A mA hA
      (fun n z ↦ Wn n x z*u z) (fun z ↦ W x z*u z) (fun z ↦ (D*U*w x)*(w z*w z))
      (hI.const_mul _)
      (fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg hD hU) (hw x)) (mul_nonneg (hw z) (hw z)))
      (fun n ↦ ((mWn n).comp (measurable_const.prodMk measurable_id)).mul mu)
      (fun n z ↦ hPt n x z) (fun z ↦ (tW x z).mul tendsto_const_nhds))

include mA hA hw hI in
/-- The normalization matrix and extended kernel have joint cutoff limits.
A common endpoint envelope controls every entry of the truncated kernels. -/
theorem compactExtendedKernel_cutoff_estimates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : X → X → ℝ) (mB : Measurable (Function.uncurry B))
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ x y, ‖B x y‖ ≤ C*w x*w y) (k : ℕ)
    (F G : ι → X → ℝ) (mF : ∀ i, Measurable (F i)) (mG : ∀ i, Measurable (G i))
    (weF : ∀ i, ∃ V : ℝ, 0 ≤ V ∧ ∀ x, ‖F i x‖ ≤ V*w x)
    (weG : ∀ i, ∃ V : ℝ, 0 ≤ V ∧ ∀ x, ‖G i x‖ ≤ V*w x) :
    (Tendsto (fun n ↦ propagationPairing (μ.restrict (A n)) B k F G) atTop
      (𝓝 (propagationPairing μ B k F G))) ∧
    ((propagationPairing μ B k F G).det ≠ 0 →
    (∀ x y, Tendsto (fun n ↦ compactExtendedKernel (μ.restrict (A n)) B k F G x y) atTop
        (𝓝 (compactExtendedKernel μ B k F G x y))) ∧
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ n in atTop, ∀ x y,
      ‖compactExtendedKernel (μ.restrict (A n)) B k F G x y‖ ≤ E*w x*w y) := by
  let I := ∫ z, w z*w z ∂μ
  have hI₀ : 0 ≤ I := integral_nonneg (fun z ↦ mul_nonneg (hw z) (hw z))
  let Wn (n : ℕ) := propagationSum (μ.restrict (A n)) B k
  let W := propagationSum μ B k
  let D := ∑ m ∈ Finset.range k, C*(C*I)^m
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hW (n : ℕ) (x y : X) : ‖Wn n x y‖ ≤ D*w x*w y := by
    simp only [Wn,propagationSum,D,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
      norm_kernelPropagation_le_product_envelope μ w hw hI B C hC hB _ Measure.restrict_le_self m x y)
  have tW (x y : X) : Tendsto (fun n ↦ Wn n x y) atTop (𝓝 (W x y)) := by
    simp only [Wn,W,propagationSum]
    exact tendsto_finsetSum _ fun m _ ↦ tendsto_kernelPropagation_restrict_of_product_envelope
      μ w hw hI B C hC hB A mA hA mB m x y
  have mW (n : ℕ) : Measurable (Function.uncurry (Wn n)) := measurable_propagationSum B mB k
  choose E₀ hE₀ hEF using weF
  choose V₀ hV₀ hVG using weG
  have hT (i : ι) := endpoint_restrict_estimates μ A mA hA w hw hI (G i) (mG i) (V₀ i) (hV₀ i) (hVG i)
    Wn W mW D hD hW tW
  have hL (i : ι) := endpoint_restrict_estimates μ A mA hA w hw hI (F i) (mF i) (E₀ i) (hE₀ i) (hEF i)
    (fun n x y ↦ Wn n y x) (fun x y ↦ W y x) (fun n ↦ (mW n).comp measurable_swap) D hD
    (fun n x y ↦ (hW n y x).trans_eq (by ring)) (fun x y ↦ tW y x)
  choose U hU hUB mUn hUL using hT
  choose V hV hVB _ hVL using hL
  have hVB' (i : ι) (n : ℕ) (x : X) :
      ‖propagatedInitial (μ.restrict (A n)) B k F i x‖ ≤ V i*w x := by
    simpa only [propagatedInitial,Wn,mul_comm] using hVB i n x
  have hVL' (i : ι) (x : X) :
      Tendsto (fun n ↦ propagatedInitial (μ.restrict (A n)) B k F i x) atTop
        (𝓝 (propagatedInitial μ B k F i x)) := by
    simpa only [propagatedInitial,Wn,W,mul_comm] using hVL i x
  have hA' : Tendsto (fun n ↦ propagationPairing (μ.restrict (A n)) B k F G) atTop
      (𝓝 (propagationPairing μ B k F G)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    refine tendsto_integral_restrict_of_dominated μ A mA hA
      (fun n x ↦ F i x * propagatedTerminal (μ.restrict (A n)) B k G j x)
      (fun x ↦ F i x * propagatedTerminal μ B k G j x)
      (fun x ↦ (E₀ i*U j)*(w x*w x)) (hI.const_mul _)
      (fun x ↦ mul_nonneg (mul_nonneg (hE₀ i) (hU j)) (mul_nonneg (hw x) (hw x)))
      (fun n ↦ (mF i).mul (mUn j n)) (fun n x ↦ ?_) (fun x ↦ tendsto_const_nhds.mul (hUL j x))
    rw [norm_mul]
    exact (mul_le_mul (hEF i x) (hUB j n x) (norm_nonneg _) (mul_nonneg (hE₀ i) (hw x))).trans_eq (by ring)
  refine ⟨hA', fun hNZ ↦ ?_⟩
  let M (n : ℕ) := (propagationPairing (μ.restrict (A n)) B k F G)⁻¹
  let M₀ := (propagationPairing μ B k F G)⁻¹
  have hInv : Tendsto M atTop (𝓝 M₀) :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; fun_prop)).tendsto.comp hA'
  have htM (i j : ι) : Tendsto (fun n ↦ M n i j) atTop (𝓝 (M₀ i j)) :=
    (show Continuous (fun a : Matrix ι ι ℝ ↦ a i j) by fun_prop).continuousAt.tendsto.comp hInv
  constructor
  · intro x y
    unfold compactExtendedKernel
    exact (tendsto_finsetSum _ fun i _ ↦ (hUL i x).mul
      (tendsto_finsetSum _ fun j _ ↦ (htM i j).mul (hVL' j y))).sub (tW x y)
  · let J (i j : ι) := ‖M₀ i j‖ + 1
    have hJ (i j : ι) : 0 ≤ J i j := by dsimp [J]; positivity
    have hJM : ∀ᶠ n in atTop, ∀ i j, ‖M n i j‖ ≤ J i j := by
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      exact ((htM i j).norm.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le
    let P := ∑ i, U i * ∑ j, J i j * V j
    have hP : 0 ≤ P := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hU i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hJ i j) (hV j))
    refine ⟨P+D,add_nonneg hP hD,?_⟩
    filter_upwards [hJM] with n hn x y
    unfold compactExtendedKernel
    have hOcc : ‖∑ i, propagatedTerminal (μ.restrict (A n)) B k G i x *
        ∑ j, M n i j * propagatedInitial (μ.restrict (A n)) B k F j y‖ ≤ P*w x*w y := by
      refine (norm_sum_le _ _).trans ?_
      simp only [P,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul]
      have he : (U i*w x)*((∑ j, J i j*V j)*w y) = U i*(∑ j, J i j*V j)*w x*w y := by ring
      refine (mul_le_mul (hUB i n x) ?_ (norm_nonneg _) (mul_nonneg (hU i) (hw x))).trans_eq he
      apply (norm_sum_le _ _).trans
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (hn i j) (hVB' j n y) (norm_nonneg _) (hJ i j)).trans_eq (by ring)
    exact ((norm_sub_le _ _).trans (add_le_add hOcc (hW n x y))).trans_eq (by ring)

end Envelope

end HalfSpaceKPZ.Polymer
