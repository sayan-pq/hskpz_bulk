module

public import HalfSpaceKPZ.Polymer.CompactExtendedKernelMap

/-! # Compact quadrature for the endpoint pairing and extended kernel -/

noncomputable section

public section

open Filter MeasureTheory Set Matrix
open scoped Topology
local infixr:25 " →ₛ " => SimpleFunc

namespace HalfSpaceKPZ.Polymer

section Compact

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [SecondCountableTopology X] [T1Space X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ] (q : ℕ → (X →ₛ X))

omit [PseudoMetricSpace X] [CompactSpace X] [SecondCountableTopology X] [T1Space X] [BorelSpace X] in
private theorem tendsto_integral_map_of_bounded (f : ℕ → X → ℝ) (g : X → ℝ)
    (mf : ∀ n, Measurable (f n)) (C : ℝ) (hB : ∀ n x, ‖f n x‖ ≤ C)
    (ht : ∀ x, Tendsto (fun n ↦ f n (q n x)) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ.map (q n)) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have he : (fun n ↦ ∫ x, f n x ∂μ.map (q n)) = fun n ↦ ∫ x, f n (q n x) ∂μ := by
    funext n
    exact integral_map (q n).measurable.aemeasurable (mf n).aestronglyMeasurable
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Eventually.of_forall fun n ↦ ((mf n).comp (q n).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ hB n (q n x))
    (integrable_const _) (Eventually.of_forall ht)

omit [T1Space X] in
private theorem propagationSum_map_estimates (hlim : ∀ x, Tendsto (fun n ↦ q n x) atTop (𝓝 x))
    (B : X → X → ℝ) (hB : Continuous (Function.uncurry B)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n x y, ‖propagationSum (μ.map (q n)) B k x y‖ ≤ C) ∧
      (∀ n, Measurable (Function.uncurry (propagationSum (μ.map (q n)) B k))) ∧
      (∀ {x y : X} {xs ys : ℕ → X}, Tendsto xs atTop (𝓝 x) → Tendsto ys atTop (𝓝 y) →
        Tendsto (fun n ↦ propagationSum (μ.map (q n)) B k (xs n) (ys n)) atTop
          (𝓝 (propagationSum μ B k x y))) := by
  obtain ⟨D,hD⟩ := (isCompact_univ (X := X × X)).exists_bound_of_continuousOn hB.continuousOn
  let C := max D 0
  have hCn : 0 ≤ C := le_max_right _ _
  have hC (x y : X) : ‖B x y‖ ≤ C := (hD (x,y) (mem_univ _)).trans (le_max_left _ _)
  let A := ∑ m ∈ Finset.range k, C*(C*μ.real univ)^m
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  refine ⟨A, Finset.sum_nonneg fun m _ ↦ by positivity, ?_, ?_, ?_⟩
  · intro n x y
    unfold propagationSum
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro m _
    have h := norm_kernelPropagation_le (μ.map (q n)) (S := univ) (Eventually.of_forall fun _ ↦ mem_univ _)
      B hCn (fun x _ y _ ↦ hC x y) m x y (mem_univ _) (mem_univ _)
    have hMass : (μ.map (q n)).real univ = μ.real univ := by
      simp only [Measure.real, Measure.map_apply (q n).measurable MeasurableSet.univ, preimage_univ]
    simpa only [hMass] using h
  · intro n
    exact measurable_propagationSum B hB.measurable k
  · intro x y xs ys tx ty
    unfold propagationSum
    refine tendsto_finsetSum _ fun m _ ↦ ?_
    apply tendsto_kernelPropagation_map_of_compact μ (S := univ) isCompact_univ MeasurableSet.univ
      (Eventually.of_forall fun _ ↦ mem_univ _) q (fun _ _ _ ↦ mem_univ _) (fun x _ ↦ hlim x)
      B hB.measurable hB.continuousOn m (mem_univ _) (mem_univ _) tx ty <;>
      exact Eventually.of_forall fun _ ↦ mem_univ _

omit [T1Space X] in
private theorem endpoint_map_estimates (hlim : ∀ x, Tendsto (fun n ↦ q n x) atTop (𝓝 x))
    (u : X → ℝ) (hu : Continuous u) (Wn : ℕ → X → X → ℝ) (W : X → X → ℝ)
    (mWn : ∀ n, Measurable (Function.uncurry (Wn n)))
    (C : ℝ) (hCn : 0 ≤ C) (hC : ∀ n x y, ‖Wn n x y‖ ≤ C)
    (hW : ∀ {x y} {xs ys : ℕ → X}, Tendsto xs atTop (𝓝 x) → Tendsto ys atTop (𝓝 y) →
      Tendsto (fun n ↦ Wn n (xs n) (ys n)) atTop (𝓝 (W x y))) :
    let Fn := fun n x ↦ u x + ∫ y, Wn n x y * u y ∂μ.map (q n)
    let F := fun x ↦ u x + ∫ y, W x y * u y ∂μ
    ∃ A : ℝ, 0 ≤ A ∧ (∀ n x, ‖Fn n x‖ ≤ A) ∧
      (∀ n, Measurable (Fn n)) ∧
      ∀ {x} {xs : ℕ → X}, Tendsto xs atTop (𝓝 x) →
        Tendsto (fun n ↦ Fn n (xs n)) atTop (𝓝 (F x)) := by
  intro Fn F
  obtain ⟨U,hU⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn hu.continuousOn
  let V := max U 0
  have hVn : 0 ≤ V := le_max_right _ _
  have hV (x : X) : ‖u x‖ ≤ V := (hU x (mem_univ _)).trans (le_max_left _ _)
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  refine ⟨V+C*V*μ.real univ, by positivity, ?_, ?_, ?_⟩
  · intro n x
    have hInt := norm_integral_le_of_norm_le_const (μ := μ.map (q n)) (f := fun y ↦ Wn n x y * u y) (C := C*V)
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul (hC n x y) (hV y) (norm_nonneg _) hCn)
    have hMass : (μ.map (q n)).real univ = μ.real univ := by
      simp only [Measure.real, Measure.map_apply (q n).measurable MeasurableSet.univ, preimage_univ]
    exact (norm_add_le _ _).trans (add_le_add (hV x) (hInt.trans_eq (by rw [hMass])))
  · intro n
    exact hu.measurable.add
      (((mWn n).mul (hu.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable)
  · intro x xs hx
    refine (hu.continuousAt.tendsto.comp hx).add ?_
    refine tendsto_integral_map_of_bounded μ q (fun n y ↦ Wn n (xs n) y * u y)
      (fun y ↦ W x y * u y)
      (fun n ↦ ((mWn n).comp (measurable_const.prodMk measurable_id)).mul hu.measurable)
      (C*V) (fun n y ↦ ?_) (fun y ↦ (hW hx (hlim y)).mul (hu.continuousAt.tendsto.comp (hlim y)))
    rw [norm_mul]
    exact mul_le_mul (hC n _ _) (hV y) (norm_nonneg _) hCn

omit [T1Space X] in
/-- The small normalization matrix converges entrywise under compact quadrature. -/
theorem tendsto_propagationPairing_map [T1Space X] {ι : Type*}
    (hlim : ∀ x, Tendsto (fun n ↦ q n x) atTop (𝓝 x)) (B : X → X → ℝ)
    (hB : Continuous (Function.uncurry B)) (k : ℕ)
    (F G : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i)) :
    Tendsto (fun n ↦ propagationPairing (μ.map (q n)) B k F G) atTop
      (𝓝 (propagationPairing μ B k F G)) := by
  obtain ⟨C,hCn,hC,mW,hW⟩ := propagationSum_map_estimates μ q hlim B hB k
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨A,hAn,hA,mG',hG'⟩ := endpoint_map_estimates μ q hlim (G j) (hG j)
    (fun n ↦ propagationSum (μ.map (q n)) B k) (propagationSum μ B k) mW C hCn hC hW
  obtain ⟨U,hU⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn (hF i).continuousOn
  have hV (x : X) : ‖F i x‖ ≤ max U 0 := (hU x (mem_univ _)).trans (le_max_left _ _)
  refine tendsto_integral_map_of_bounded μ q
    (fun n x ↦ F i x * propagatedTerminal (μ.map (q n)) B k G j x)
    (fun x ↦ F i x * propagatedTerminal μ B k G j x)
    (fun n ↦ (hF i).measurable.mul (mG' n)) (max U 0 * A) ?_ ?_
  · intro n x
    rw [norm_mul]
    exact mul_le_mul (hV x) (hA n x) (norm_nonneg _) (le_max_right _ _)
  · intro x
    exact ((hF i).continuousAt.tendsto.comp (hlim x)).mul (hG' (hlim x))

/-- Compact quadrature converges for the assembled extended kernel and its
Fredholm determinant under any measurable mask. -/
theorem tendsto_simpleFuncFredholmDet_compactExtendedKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hlim : ∀ x, Tendsto (fun n ↦ q n x) atTop (𝓝 x)) (B : X → X → ℝ)
    (hB : Continuous (Function.uncurry B)) (k : ℕ)
    (F G : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (hNZ : (propagationPairing μ B k F G).det ≠ 0) (T : Set X) :
    Tendsto (fun n ↦ simpleFuncFredholmDet (μ.restrict T) (q n)
      (compactExtendedKernel (μ.map (q n)) B k F G)) atTop
      (𝓝 (gramFredholmDet (μ.restrict T) (compactExtendedKernel μ B k F G))) := by
  obtain ⟨C,hCn,hC,mW,hW⟩ := propagationSum_map_estimates μ q hlim B hB k
  let Wn (n : ℕ) := propagationSum (μ.map (q n)) B k
  let W := propagationSum μ B k
  have hT (i : ι) := endpoint_map_estimates μ q hlim (G i) (hG i) Wn W mW C hCn hC hW
  have hI (i : ι) := endpoint_map_estimates μ q hlim (F i) (hF i)
    (fun n x y ↦ Wn n y x) (fun x y ↦ W y x)
    (fun n ↦ (mW n).comp measurable_swap) C hCn (fun n x y ↦ hC n y x)
    (fun hx hy ↦ hW hy hx)
  choose CT hCT hTB _ hTL using hT
  choose CI hCI hIB _ hIL using hI
  let A (n : ℕ) := (propagationPairing (μ.map (q n)) B k F G)⁻¹
  let A₀ := (propagationPairing μ B k F G)⁻¹
  have hInv : Tendsto A atTop (𝓝 A₀) :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; fun_prop)).tendsto.comp
      (tendsto_propagationPairing_map μ q hlim B hB k F G hF hG)
  have hEnt (i j : ι) : Tendsto (fun n ↦ A n i j) atTop (𝓝 (A₀ i j)) :=
    (show Continuous (fun a : Matrix ι ι ℝ ↦ a i j) by fun_prop).continuousAt.tendsto.comp hInv
  let D (i j : ι) := ‖A₀ i j‖+1
  have hDB : ∀ᶠ n in atTop, ∀ i j, ‖A n i j‖ ≤ D i j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact ((hEnt i j).norm.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le
  let E := (∑ i, CT i * ∑ j, D i j * CI j) + C
  have hE : 0 ≤ E := by
    unfold E D
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hCT i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hCI j))) hCn
  refine tendsto_simpleFuncFredholmDet_of_kernelLimit (μ.restrict T) (S := univ)
    (Eventually.of_forall fun _ ↦ mem_univ _) q _ _ (g := fun _ ↦ E) (integrable_const _)
    (fun _ ↦ hE) ?_ ?_
  · filter_upwards [hDB] with n hn x _ y _
    unfold compactExtendedKernel
    apply (norm_sub_le _ _).trans (add_le_add ?_ (hC n _ _))
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    apply mul_le_mul (hTB i n _) ?_ (norm_nonneg _) (hCT i)
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    refine mul_le_mul (hn i j) ?_ (norm_nonneg _) (by unfold D; positivity)
    simpa only [propagatedInitial, Wn, mul_comm] using hIB j n ((q n) y)
  · intro x _ y _
    unfold compactExtendedKernel
    apply Tendsto.sub _ (hW (hlim x) (hlim y))
    exact tendsto_finsetSum _ fun i _ ↦ (hTL i (hlim x)).mul
      (tendsto_finsetSum _ fun j _ ↦ (hEnt i j).mul (by
        simpa only [propagatedInitial, Wn, W, mul_comm] using hIL j (hlim y)))

end Compact

end HalfSpaceKPZ.Polymer
