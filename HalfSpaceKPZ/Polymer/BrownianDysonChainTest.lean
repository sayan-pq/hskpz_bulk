module

public import HalfSpaceKPZ.Polymer.PoissonDysonVisibleGridLimit
public import HalfSpaceKPZ.Polymer.BrownianDysonLamperti
public import HalfSpaceKPZ.Probability.UnitProductTestExt

/-! # Backward cylinder tests for the ordered Brownian Dyson joint density -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem lintegral_pi_headTail {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {k : ℕ}
    (F : (Fin (k+1) → E) → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ y : E, ∫⁻ z : Fin k → E, F (Fin.cons y z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ E) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  have he' : MeasurePreserving e.symm volume volume := he.symm e
  rw [← he'.lintegral_comp_emb e.symm.measurableEmbedding F]
  change (∫⁻ p : E × (Fin k → E), (F ∘ e.symm) p ∂volume.prod volume) = _
  rw [lintegral_prod _ (mF.comp e.symm.measurable).aemeasurable]
  apply lintegral_congr fun y ↦ lintegral_congr fun z ↦ congrArg F ?_
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  · simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

private theorem brownianDysonVisibleGridTest_measurable {m : ℕ}
    (grid : List (ℝ≥0 × ((Fin m → ℝ) →ᵇ ℝ))) (s : ℝ≥0) :
    Measurable (brownianDysonVisibleGridTest grid s) := by
  induction grid generalizing s with
  | nil => exact measurable_const
  | cons p rest ih =>
    rcases p with ⟨t,G⟩
    by_cases h : s<t
    · have := isMarkovKernel_brownianDysonKernel (n := m)
        (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr h)))
      change Measurable (fun x ↦ brownianDysonVisibleGridTest ((t,G)::rest) s x)
      rw [show (fun x ↦ brownianDysonVisibleGridTest ((t,G)::rest) s x) =
        (fun x ↦ ∫ y, G y * brownianDysonVisibleGridTest rest t y ∂brownianDysonKernel ((t:ℝ)-(s:ℝ)).toNNReal x)
        from funext fun x ↦ by rw [brownianDysonVisibleGridTest, ite_eq_left h]]
      exact ((G.measurable.mul (ih t)).stronglyMeasurable.integral_kernel
        (κ := brownianDysonKernel ((t:ℝ)-(s:ℝ)).toNNReal)).measurable
    · have he : brownianDysonVisibleGridTest ((t,G)::rest) s = fun _ ↦ 0 :=
        funext fun x ↦ by rw [brownianDysonVisibleGridTest,ite_eq_right h]
      rw [he]
      exact measurable_const

private theorem brownianDysonVisibleGridTest_unit {m : ℕ}
    (grid : List (ℝ≥0 × ((Fin m → ℝ) →ᵇ ℝ)))
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) (s : ℝ≥0) (x : Fin m → ℝ) :
    brownianDysonVisibleGridTest grid s x ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing s x with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons p rest ih =>
    rcases p with ⟨t,G⟩
    by_cases h : s<t
    · have := isMarkovKernel_brownianDysonKernel (n := m)
        (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr h)))
      rw [brownianDysonVisibleGridTest,ite_eq_left h]
      have hm := G.measurable.mul (brownianDysonVisibleGridTest_measurable rest t)
      have hb (y : Fin m → ℝ) : G y * brownianDysonVisibleGridTest rest t y ∈ Icc (0:ℝ) 1 := by
        have h₀ := hG _ List.mem_cons_self y
        have h₁ := ih (fun q hq ↦ hG q (List.mem_cons_of_mem _ hq)) t y
        exact ⟨mul_nonneg h₀.1 h₁.1, (mul_le_of_le_one_right h₀.1 h₁.2).trans h₀.2⟩
      have hi : Integrable (fun y ↦ G y * brownianDysonVisibleGridTest rest t y)
          (brownianDysonKernel ((t:ℝ)-(s:ℝ)).toNNReal x) :=
        (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hb y).1]; exact (hb y).2)
      refine ⟨integral_nonneg fun y ↦ (hb y).1, ?_⟩
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono hi (integrable_const (1:ℝ)) (fun y ↦ (hb y).2)
    · rw [brownianDysonVisibleGridTest,ite_eq_right h]
      exact ⟨le_rfl,zero_le_one⟩

private def brownianDysonTailProduct {m k : ℕ} (T : Fin (k+1) → ℝ≥0)
    (G : Fin (k+1) → (Fin m → ℝ) →ᵇ ℝ) (x : Fin (k+1) → Fin m → ℝ) : ℝ≥0∞ :=
  ∏ j : Fin k, brownianDysonDensity ((T j.succ:ℝ)-(T j.castSucc:ℝ)).toNNReal
    (x j.castSucc) (x j.succ) * ENNReal.ofReal (G j.succ (x j.succ))

private theorem measurable_brownianDysonTailProduct {m k : ℕ} (T : Fin (k+1) → ℝ≥0)
    (G : Fin (k+1) → (Fin m → ℝ) →ᵇ ℝ) : Measurable (brownianDysonTailProduct T G) :=
  Finset.measurable_prod _ fun j _ ↦ by
    have ma : Measurable (fun x : Fin (k+1) → Fin m → ℝ ↦ x j.castSucc) := measurable_pi_apply _
    have mb : Measurable (fun x : Fin (k+1) → Fin m → ℝ ↦ x j.succ) := measurable_pi_apply _
    exact ((measurable_brownianDysonDensity _).comp (ma.prodMk mb)).mul
      (((G j.succ).measurable.comp mb).ennreal_ofReal)

private theorem brownianDysonTailProduct_cons {m k : ℕ} (T : Fin (k+2) → ℝ≥0)
    (G : Fin (k+2) → (Fin m → ℝ) →ᵇ ℝ) (x y : Fin m → ℝ) (z : Fin k → Fin m → ℝ) :
    brownianDysonTailProduct T G (Fin.cons x (Fin.cons y z)) =
      brownianDysonDensity ((T 1:ℝ)-(T 0:ℝ)).toNNReal x y * ENNReal.ofReal (G 1 y) *
        brownianDysonTailProduct (fun j ↦ T j.succ) (fun j ↦ G j.succ) (Fin.cons y z) := by
  simp only [brownianDysonTailProduct, Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.castSucc_zero,Fin.succ_zero_eq_one, Fin.castSucc_succ]

private theorem lintegral_brownianDysonTailProduct {m k : ℕ} (T : Fin (k+1) → ℝ≥0)
    (hT : StrictMono T) (G : Fin (k+1) → (Fin m → ℝ) →ᵇ ℝ)
    (hG : ∀ i x, G i x ∈ Icc (0:ℝ) 1) (x : Fin m → ℝ) (hx : StrictMono x) :
    (∫⁻ z : Fin k → Fin m → ℝ, brownianDysonTailProduct T G (Fin.cons x z)) =
      ENNReal.ofReal (brownianDysonVisibleGridTest
        (List.ofFn fun j : Fin k ↦ (T j.succ,G j.succ)) (T 0) x) := by
  induction k generalizing x with
  | zero =>
    simp [brownianDysonTailProduct, brownianDysonVisibleGridTest]
    exact Measure.pi_univ _ |>.trans (by simp)
  | succ k ih =>
    let t (j : Fin (k+1)) := T j.succ
    let g (j : Fin (k+1)) := G j.succ
    have ht : StrictMono t := hT.comp Fin.strictMono_succ
    let grid := List.ofFn fun j : Fin k ↦ (t j.succ,g j.succ)
    let F (y : Fin m → ℝ) := brownianDysonVisibleGridTest grid (t 0) y
    have hGrid : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1 := by
      intro p hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact hG _
    have mF : Measurable F := brownianDysonVisibleGridTest_measurable grid (t 0)
    have hF (y : Fin m → ℝ) : F y ∈ Icc (0:ℝ) 1 :=
      brownianDysonVisibleGridTest_unit grid hGrid _ y
    have h01 : T 0 < T 1 := hT (by simp)
    let d := ((T 1:ℝ)-(T 0:ℝ)).toNNReal
    let I (y : Fin m → ℝ) := G 1 y * F y
    have mI : Measurable I := (G 1).measurable.mul mF
    have hI (y : Fin m → ℝ) : I y ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hG 1 y).1 (hF y).1, (mul_le_of_le_one_right (hG 1 y).1 (hF y).2).trans (hG 1 y).2⟩
    have := isMarkovKernel_brownianDysonKernel (n := m)
      (Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr h01)))
    have hi : Integrable I (brownianDysonKernel d x) :=
      (integrable_const (1:ℝ)).mono' mI.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hI y).1]; exact (hI y).2)
    have hR : (List.ofFn fun j : Fin (k+1) ↦ (T j.succ,G j.succ)) = (T 1,G 1)::grid := by
      rw [List.ofFn_succ]
      rfl
    have mCons : Measurable (fun z : Fin (k+1) → Fin m → ℝ ↦ @Fin.cons (k+1) (fun _ ↦ Fin m → ℝ) x z) := by
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.cons_zero] using (measurable_const (a := x))
      · simpa only [Fin.cons_succ] using (measurable_pi_apply j)
    have mf : Measurable (fun z : Fin (k+1) → Fin m → ℝ ↦
        brownianDysonTailProduct T G (Fin.cons x z)) :=
      (measurable_brownianDysonTailProduct T G).comp mCons
    rw [lintegral_pi_headTail _ mf, hR, brownianDysonVisibleGridTest,ite_eq_left h01]
    change (∫⁻ y : Fin m → ℝ, ∫⁻ z : Fin k → Fin m → ℝ,
      brownianDysonTailProduct T G (Fin.cons x (Fin.cons y z))) =
        ENNReal.ofReal (∫ y, I y ∂brownianDysonKernel d x)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y ↦ (hI y).1),
      brownianDysonKernel_apply_of_strictMono d hx,
      lintegral_withDensity_eq_lintegral_mul _ _
        mI.ennreal_ofReal]
    · apply lintegral_congr
      intro y
      simp_rw [brownianDysonTailProduct_cons]
      have m : Measurable (fun z : Fin k → Fin m → ℝ ↦ brownianDysonTailProduct t g (Fin.cons y z)) :=
        (measurable_brownianDysonTailProduct t g).comp
          (by
            apply Measurable.of_eval
            intro i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simpa only [Fin.cons_zero] using (measurable_const (a := y))
            · simpa only [Fin.cons_succ] using (measurable_pi_apply j))
      rw [lintegral_const_mul _ m]
      by_cases hy : StrictMono y
      · rw [ih t ht g (fun j ↦ hG j.succ) y hy]
        change brownianDysonDensity d x y * ENNReal.ofReal (G 1 y) * ENNReal.ofReal (F y) =
          brownianDysonDensity d x y * ENNReal.ofReal (I y)
        rw [show ENNReal.ofReal (I y) = ENNReal.ofReal (G 1 y) * ENNReal.ofReal (F y) from
          ENNReal.ofReal_mul (hG 1 y).1, mul_assoc]
      · simp [brownianDysonDensity,hy]
    · exact (measurable_brownianDysonDensity d).comp measurable_prodMk_left



private theorem brownianDysonTransitionDensity_nonneg_ordered {m : ℕ} {D : ℝ≥0}
    (hD : 0 < D) {x y : Fin m → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    0 ≤ brownianDysonTransitionDensity D x y := by
  have hv (z : Fin m → ℝ) (hz : StrictMono z) : 0 ≤ (Matrix.vandermonde z).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
      sub_nonneg.mpr (hz (Finset.mem_Ioi.mp hj)).le
  unfold brownianDysonTransitionDensity
  exact mul_nonneg (div_nonneg (hv y hy) (hv x hx)) (brownianDeterminantTransition_pos hD x y hx hy).le

/-- The explicit Dyson probability measure on an increasing positive time grid. -/
@[expose] def brownianDysonPositiveGridMeasure {m k : ℕ} (T : Fin (k+1) → ℝ) :
    Measure (Fin (k+1) → Fin m → ℝ) :=
  (volume.restrict (strictOUGridChamber (Fin (k+1)) m)).withDensity
    (fun x ↦ ENNReal.ofReal (brownianDysonChainDensity T x))

theorem isProbabilityMeasure_brownianDysonPositiveGridMeasure {k : ℕ} (n : ℕ)
    (T : Fin (k+1) → ℝ) (hT : StrictMono T) (hPos : ∀ j, 0 < T j) :
    IsProbabilityMeasure (brownianDysonPositiveGridMeasure (m := n+1) T) := by
  rw [brownianDysonPositiveGridMeasure, ← map_hermitePhysicalPathLaw_brownianGrid_eq_withDensity n T hT hPos]
  apply (Measure.isProbabilityMeasure_map_iff _).2 inferInstance
  exact (Measurable.of_eval fun j ↦ Measurable.of_eval fun i : Fin (n+1) ↦
    (ContinuousMap.measurable_eval (i.rev,Real.log (T j)/2)).const_mul (√(T j))).aemeasurable

private theorem brownianDysonTailProduct_eq_chainWeight {m k : ℕ} (T : Fin (k+1) → ℝ≥0)
    (hT : StrictMono T) (G : Fin (k+1) → (Fin m → ℝ) →ᵇ ℝ)
    (hG : ∀ i x, G i x ∈ Icc (0:ℝ) 1) (x : Fin (k+1) → Fin m → ℝ) :
    brownianDysonOrderedEntranceDensity (T 0) (x 0) * ENNReal.ofReal (G 0 (x 0)) *
        brownianDysonTailProduct T G x =
      (strictOUGridChamber (Fin (k+1)) m).indicator
        (fun x ↦ ENNReal.ofReal (brownianDysonChainDensity (fun i ↦ (T i : ℝ)) x) *
          ENNReal.ofReal (∏ i, G i (x i))) x := by
  classical
  by_cases hx : x ∈ strictOUGridChamber (Fin (k+1)) m
  · have ht (j : Fin k) : 0 < ((T j.succ:ℝ)-(T j.castSucc:ℝ)).toNNReal :=
      Real.toNNReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hT Fin.castSucc_lt_succ)))
    have hD (j : Fin k) : 0 ≤ brownianDysonTransitionDensity ((T j.succ:ℝ)-(T j.castSucc:ℝ)).toNNReal
        (x j.castSucc) (x j.succ) :=
      brownianDysonTransitionDensity_nonneg_ordered (ht j) (hx j.castSucc) (hx j.succ)
    have hE : 0 ≤ brownianDysonEntranceDensity (T 0) (x 0) := by
      unfold brownianDysonEntranceDensity
      exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _) (sq_nonneg _))
        (by positivity)
    rw [Set.indicator_of_mem hx, brownianDysonChainDensity, Real.toNNReal_coe,
      ENNReal.ofReal_mul hE, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hD j),
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (hG j (x j)).1),
      brownianDysonOrderedEntranceDensity, ite_eq_left (hx 0), brownianDysonTailProduct]
    simp only [brownianDysonDensity, ite_eq_left (hx _)]
    rw [Finset.prod_mul_distrib, Fin.prod_univ_succ]
    ac_rfl
  · rw [Set.indicator_of_notMem hx]
    change ¬ (∀ j, StrictMono (x j)) at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    refine Fin.cases (fun hi ↦ ?_) (fun j hi ↦ ?_) i hi
    · simp [brownianDysonOrderedEntranceDensity,hi]
    · have h0 : brownianDysonTailProduct T G x = 0 := by
        unfold brownianDysonTailProduct
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [brownianDysonDensity,hi])
      simp [h0]

/-- The explicit ordered finite Dyson density integrates every unit-range
product of cut tests by the exact backward kernel recursion. -/
theorem integral_brownianDysonPositiveGridMeasure_productTest {m k : ℕ}
    (T : Fin (k+1) → ℝ≥0) (hT : StrictMono T) (hPos : 0 < T 0)
    (G : Fin (k+1) → (Fin m → ℝ) →ᵇ ℝ) (hG : ∀ i x, G i x ∈ Icc (0:ℝ) 1) :
    (∫ x, ∏ i, G i (x i) ∂brownianDysonPositiveGridMeasure (fun j ↦ (T j:ℝ))) =
      ∫ y, G 0 y * brownianDysonVisibleGridTest
        (List.ofFn fun j : Fin k ↦ (T j.succ,G j.succ)) (T 0) y
        ∂(brownianDysonOrderedEntranceLaw (n := m) hPos : Measure (Fin m → ℝ)) := by
  let C := strictOUGridChamber (Fin (k+1)) m
  let D := fun x : Fin (k+1) → Fin m → ℝ ↦
    ENNReal.ofReal (brownianDysonChainDensity (fun j ↦ (T j:ℝ)) x)
  let g := fun x : Fin (k+1) → Fin m → ℝ ↦ ∏ i, G i (x i)
  let π := brownianDysonPositiveGridMeasure (m := m) (fun j ↦ (T j:ℝ))
  let I := fun y ↦ G 0 y * brownianDysonVisibleGridTest
    (List.ofFn fun j : Fin k ↦ (T j.succ,G j.succ)) (T 0) y
  let Entrance := brownianDysonOrderedEntranceDensity (n := m) (T 0)
  have mD : Measurable D := (measurable_brownianDysonChainDensity _).ennreal_ofReal
  have mg : Measurable g := Finset.measurable_prod _ fun i _ ↦ (G i).measurable.comp (measurable_pi_apply i)
  have mI : Measurable I := (G 0).measurable.mul (brownianDysonVisibleGridTest_measurable _ _)
  have mE : Measurable Entrance := measurable_brownianDysonOrderedEntranceDensity _
  have hList : ∀ p ∈ (List.ofFn fun j : Fin k ↦ (T j.succ,G j.succ)), ∀ y, p.2 y ∈ Icc (0:ℝ) 1 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact hG _
  have hI (y : Fin m → ℝ) : 0 ≤ I y := mul_nonneg (hG 0 y).1
    (brownianDysonVisibleGridTest_unit _ hList _ y).1
  change (∫ x, g x ∂π) = ∫ y, I y ∂volume.withDensity Entrance
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ (hG i (x i)).1) mg.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hI) mI.aestronglyMeasurable]
  congr 1
  change (∫⁻ x, ENNReal.ofReal (g x) ∂(volume.restrict C).withDensity D) =
    ∫⁻ y, ENNReal.ofReal (I y) ∂volume.withDensity Entrance
  rw [lintegral_withDensity_eq_lintegral_mul _ mD mg.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ mE mI.ennreal_ofReal, ← lintegral_indicator measurableSet_strictOUGridChamber]
  let W (x : Fin (k+1) → Fin m → ℝ) :=
    Entrance (x 0) * ENNReal.ofReal (G 0 (x 0)) * brownianDysonTailProduct T G x
  have mW : Measurable W := ((mE.comp (measurable_pi_apply 0)).mul
    (((G 0).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)).mul
      (measurable_brownianDysonTailProduct T G)
  have hW : C.indicator (D * fun x ↦ ENNReal.ofReal (g x)) = W :=
    funext fun x ↦ (brownianDysonTailProduct_eq_chainWeight T hT G hG x).symm
  rw [hW, lintegral_pi_headTail W mW]
  apply lintegral_congr
  intro y
  change (∫⁻ z : Fin k → Fin m → ℝ, Entrance y * ENNReal.ofReal (G 0 y) *
    brownianDysonTailProduct T G (Fin.cons y z)) = Entrance y * ENNReal.ofReal (I y)
  by_cases hy : StrictMono y
  · have m : Measurable (fun z : Fin k → Fin m → ℝ ↦ brownianDysonTailProduct T G (Fin.cons y z)) :=
      (measurable_brownianDysonTailProduct T G).comp (by
        apply Measurable.of_eval
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.cons_zero] using (measurable_const (a := y))
        · simpa only [Fin.cons_succ] using (measurable_pi_apply j))
    rw [lintegral_const_mul _ m, lintegral_brownianDysonTailProduct T hT G hG y hy,
      show ENNReal.ofReal (I y) = ENNReal.ofReal (G 0 y) *
        ENNReal.ofReal (brownianDysonVisibleGridTest (List.ofFn fun j : Fin k ↦ (T j.succ,G j.succ)) (T 0) y)
        from ENNReal.ofReal_mul (hG 0 y).1, mul_assoc]
  · simp [Entrance,brownianDysonOrderedEntranceDensity,hy]

/-- Positive-grid measures are determined by the tests in the exact
Brownian Dyson backward recursion. -/
theorem measure_eq_brownianDysonPositiveGridMeasure_of_productTests {k : ℕ} (n : ℕ)
    (T : Fin (k+1) → ℝ≥0) (hT : StrictMono T) (hPos : 0 < T 0)
    (μ : Measure (Fin (k+1) → Fin (n+1) → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ G : Fin (k+1) → (Fin (n+1) → ℝ) →ᵇ ℝ, (∀ i x, G i x ∈ Icc (0:ℝ) 1) →
      (∫ x, ∏ i, G i (x i) ∂μ) =
        ∫ y, G 0 y * brownianDysonVisibleGridTest
          (List.ofFn fun j : Fin k ↦ (T j.succ,G j.succ)) (T 0) y
          ∂(brownianDysonOrderedEntranceLaw (n := n+1) hPos : Measure (Fin (n+1) → ℝ))) :
    μ = brownianDysonPositiveGridMeasure (fun j ↦ (T j:ℝ)) := by
  have hPosAll (i : Fin (k+1)) : 0 < (T i:ℝ) :=
    NNReal.coe_pos.mpr (hPos.trans_le (hT.monotone (Fin.zero_le _)))
  have : IsProbabilityMeasure (brownianDysonPositiveGridMeasure (m := n+1) (fun j ↦ (T j:ℝ))) :=
    isProbabilityMeasure_brownianDysonPositiveGridMeasure n _
      (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (hT h)) hPosAll
  apply HalfSpaceKPZ.measure_eq_of_integral_unit_productTests
  intro G hG
  rw [h G hG, integral_brownianDysonPositiveGridMeasure_productTest T hT hPos G hG]

end HalfSpaceKPZ.Polymer
