module

public import HalfSpaceKPZ.Polymer.FredholmComplexAtomic
public import HalfSpaceKPZ.Polymer.FredholmComplexEnvelope
public import HalfSpaceKPZ.Polymer.FredholmCompactQuadrature

/-! # Multiplicativity of the complex Fredholm determinant on a line -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Measurability of the sum and composition appearing in the product
of two identity-plus-kernel operators. -/
theorem measurable_fredholmProductKernel {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {A B : X → X → ℂ} (mA : Measurable (Function.uncurry A)) (mB : Measurable (Function.uncurry B)) :
    Measurable (Function.uncurry (fredholmProductKernel μ A B)) := by
  let C (z : X × (X × X)) := A z.2.1 z.1*B z.1 z.2.2
  have mC : Measurable C :=
    (mA.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (mB.comp (measurable_fst.prodMk measurable_snd.snd))
  exact (mA.add mB).add mC.stronglyMeasurable.integral_prod_left'.measurable

private theorem tendsto_quantized_continuousKernel {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (K : X → X → ℂ) (hK : Continuous (Function.uncurry K)) (q : ℕ → SimpleFunc X X)
    {x y : X} (hx : Tendsto (fun n ↦ q n x) atTop (𝓝 x)) (hy : Tendsto (fun n ↦ q n y) atTop (𝓝 y)) :
    Tendsto (fun n ↦ K (q n x) (q n y)) atTop (𝓝 (K x y)) :=
  hK.continuousAt.tendsto.comp (hx.prodMk_nhds hy)

/-- Multiplicativity with a finite measure carried by a compact subset
of the real line. The quantizers transport exactly to finite matrices. -/
theorem fredholmPlusDet_mul_of_compact_support (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S : Set ℝ} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (A B : ℝ → ℝ → ℂ) (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B)) :
    fredholmPlusDet μ (fredholmProductKernel μ A B) = fredholmPlusDet μ A * fredholmPlusDet μ B := by
  obtain ⟨q,hq,hql⟩ := exists_mask_preserving_simpleFunc S univ MeasurableSet.univ
  let U (n : ℕ) (x y : ℝ) := A (q n x) (q n y)
  let V (n : ℕ) (x y : ℝ) := B (q n x) (q n y)
  let W (n : ℕ) := fredholmProductKernel μ (U n) (V n)
  obtain ⟨a,ha⟩ := (hS.prod hS).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨b,hb⟩ := (hS.prod hS).exists_bound_of_continuousOn hB.continuousOn
  let c := max 0 a
  let d := max 0 b
  have hc : 0 ≤ c := le_max_left _ _
  have hd : 0 ≤ d := le_max_left _ _
  have hU (n : ℕ) (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) : ‖U n x y‖ ≤ c :=
    (ha (q n x,q n y) ⟨(hq n x hx).1,(hq n y hy).1⟩).trans (le_max_right _ _)
  have hV (n : ℕ) (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) : ‖V n x y‖ ≤ d :=
    (hb (q n x,q n y) ⟨(hq n x hx).1,(hq n y hy).1⟩).trans (le_max_right _ _)
  have mU (n : ℕ) : Measurable (Function.uncurry (U n)) := hA.measurable.comp ((q n).measurable.prodMap (q n).measurable)
  have mV (n : ℕ) : Measurable (Function.uncurry (V n)) := hB.measurable.comp ((q n).measurable.prodMap (q n).measurable)
  have hUl (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) : Tendsto (fun n ↦ U n x y) atTop (𝓝 (A x y)) :=
    tendsto_quantized_continuousKernel A hA q (hql x hx) (hql y hy)
  have hVl (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) : Tendsto (fun n ↦ V n x y) atTop (𝓝 (B x y)) :=
    tendsto_quantized_continuousKernel B hB q (hql x hx) (hql y hy)
  have hCD (n : ℕ) (x : ℝ) (hx : x ∈ S) (z : ℝ) (hz : z ∈ S) :
      ∀ᵐ y ∂μ, ‖U n x y*V n y z‖ ≤ c*d := hμ.mono fun y hy ↦ by
    rw [norm_mul]
    exact mul_le_mul (hU n x hx y hy) (hV n y hy z hz) (norm_nonneg _) hc
  have mCD (n : ℕ) (x z : ℝ) : Measurable (fun y ↦ U n x y*V n y z) :=
    ((mU n).comp (measurable_const.prodMk measurable_id)).mul
      ((mV n).comp (measurable_id.prodMk measurable_const))
  have hW (n : ℕ) (x : ℝ) (hx : x ∈ S) (z : ℝ) (hz : z ∈ S) :
      ‖W n x z‖ ≤ c+d+(μ.real univ)*(c*d) := by
    have hInt := norm_integral_le_of_norm_le (integrable_const (c*d)) (hCD n x hx z hz)
    rw [integral_const,smul_eq_mul] at hInt
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hU n x hx z hz)
      (hV n x hx z hz))) hInt)
  have hWl (x : ℝ) (hx : x ∈ S) (z : ℝ) (hz : z ∈ S) :
      Tendsto (fun n ↦ W n x z) atTop (𝓝 (fredholmProductKernel μ A B x z)) := by
    have hl := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun n y ↦ U n x y*V n y z) (f := fun y ↦ A x y*B y z) (fun _ ↦ c*d)
      (Eventually.of_forall fun n ↦ (mCD n x z).aestronglyMeasurable) (Eventually.of_forall fun n ↦ hCD n x hx z hz)
      (integrable_const _) (hμ.mono fun y hy ↦ (hUl x hx y hy).mul (hVl y hy z hz))
    exact ((hUl x hx z hz).add (hVl x hx z hz)).add hl
  have h1 := tendsto_fredholmPlusDet_of_columnEnvelope μ U A (Eventually.of_forall mU) (g := fun _ ↦ c)
    (integrable_const _) (fun _ ↦ hc) hμ (Eventually.of_forall hU) hUl
  have h2 := tendsto_fredholmPlusDet_of_columnEnvelope μ V B (Eventually.of_forall mV) (g := fun _ ↦ d)
    (integrable_const _) (fun _ ↦ hd) hμ (Eventually.of_forall hV) hVl
  have h3 := tendsto_fredholmPlusDet_of_columnEnvelope μ W (fredholmProductKernel μ A B)
    (Eventually.of_forall fun n ↦ measurable_fredholmProductKernel μ (mU n) (mV n))
    (g := fun _ ↦ c+d+(μ.real univ)*(c*d)) (integrable_const _)
    (fun _ ↦ add_nonneg (add_nonneg hc hd) (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hc hd)))
    hμ (Eventually.of_forall hW) hWl
  exact tendsto_nhds_unique h3 ((h1.mul h2).congr fun n ↦ (fredholmPlusDet_mul_simpleFunc μ (q n) A B).symm)

private theorem fredholmPlusDet_restrict_eq_columnIndicator {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {P : Set X} (mP : MeasurableSet P) (K : X → X → ℂ) :
    fredholmPlusDet (μ.restrict P) K = fredholmPlusDet μ (fun x y ↦ P.indicator (K x) y) := by
  classical
  unfold fredholmPlusDet
  refine tsum_congr fun n ↦ ?_
  let U : Set (Fin n → X) := univ.pi (fun _ ↦ P)
  let D (x : Fin n → X) := (Matrix.of fun i j ↦ K (x i) (x j)).det
  have mU : MeasurableSet U := MeasurableSet.univ_pi (fun _ ↦ mP)
  unfold fredholmPlusTerm
  rw [← Measure.restrict_pi_pi (μ := fun _ : Fin n ↦ μ) (fun _ ↦ P),← integral_indicator mU]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  change U.indicator D x = (Matrix.of fun i j ↦ P.indicator (K (x i)) (x j)).det
  by_cases hx : ∀ j, x j ∈ P
  · rw [indicator_of_mem (by simpa [U,Set.mem_pi] using hx)]
    simp only [D,indicator_of_mem (hx _)]
  · rw [indicator_of_notMem (by simpa [U,Set.mem_pi] using hx)]
    push Not at hx
    obtain ⟨j,hj⟩ := hx
    exact (Matrix.det_eq_zero_of_column_eq_zero j (fun _ ↦ by simp only [Matrix.of_apply,indicator_of_notMem hj])).symm

/-- Multiplicativity of the complex Fredholm determinant on the real
line for continuous kernels with integrable column envelopes. -/
theorem fredholmPlusDet_mul_of_columnEnvelopes
    (A B : ℝ → ℝ → ℂ) (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    {g h : ℝ → ℝ} (ig : Integrable g) (ih : Integrable h) (g₀ : ∀ x, 0 ≤ g x) (h₀ : ∀ x, 0 ≤ h x)
    (hg : ∀ x y, ‖A x y‖ ≤ g y) (hh : ∀ x y, ‖B x y‖ ≤ h y) :
    fredholmPlusDet volume (fredholmProductKernel volume A B) =
      fredholmPlusDet volume A * fredholmPlusDet volume B := by
  let P (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  let μ (n : ℕ) := (volume : Measure ℝ).restrict (P n)
  have mP (n : ℕ) : MeasurableSet (P n) := measurableSet_Icc
  have hP (z : ℝ) : ∀ᶠ n : ℕ in atTop, z ∈ P n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |z|] with n hn
    exact abs_le.mp hn
  let W (n : ℕ) := fredholmProductKernel (μ n) A B
  let V := fredholmProductKernel volume A B
  let c := ∫ y, g y
  have hc : 0 ≤ c := integral_nonneg g₀
  have hCoeff (n : ℕ) (x z : ℝ) : ‖∫ y, A x y*B y z ∂μ n‖ ≤ c*h z := by
    have hInt := norm_integral_le_of_norm_le (f := fun y ↦ A x y*B y z) ((ig.mul_const (h z)).restrict (s := P n))
      (ae_of_all (μ n) fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul (hg x y) (hh y z) (norm_nonneg _) (g₀ _))
    exact hInt.trans ((setIntegral_le_integral (ig.mul_const _) (ae_of_all _ fun y ↦ mul_nonneg (g₀ y) (h₀ z))).trans_eq
      (integral_mul_const _ _))
  have hW (n : ℕ) (x z : ℝ) : ‖W n x z‖ ≤ g z+h z+c*h z :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hg _ _) (hh _ _))) (hCoeff n x z))
  have hV (x z : ℝ) : Tendsto (fun n ↦ W n x z) atTop (𝓝 (V x z)) := by
    unfold W V fredholmProductKernel
    apply Tendsto.const_add
    dsimp only [μ]
    simp_rw [← integral_indicator (mP _)]
    apply tendsto_integral_filter_of_dominated_convergence (fun y ↦ g y*h z)
    · exact Eventually.of_forall fun n ↦ (((hA.measurable.comp (measurable_const.prodMk measurable_id)).mul
        (hB.measurable.comp (measurable_id.prodMk measurable_const))).indicator (mP n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ P n
        · rw [indicator_of_mem hy,norm_mul]
          exact mul_le_mul (hg _ _) (hh _ _) (norm_nonneg _) (g₀ _)
        · rw [indicator_of_notMem hy,norm_zero]
          exact mul_nonneg (g₀ _) (h₀ _)
    · exact ig.mul_const _
    · exact ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ((hP y).mono fun n hn ↦
        (indicator_of_mem hn _).symm)
  have hPass (K : ℕ → ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℂ)
      (mK : ∀ n, Measurable (Function.uncurry (K n))) {r : ℝ → ℝ} (ir : Integrable r)
      (r₀ : ∀ x, 0 ≤ r x) (hr : ∀ n x y, ‖K n x y‖ ≤ r y)
      (hLim : ∀ x y, Tendsto (fun n ↦ K n x y) atTop (𝓝 (L x y))) :
      Tendsto (fun n ↦ fredholmPlusDet (μ n) (K n)) atTop (𝓝 (fredholmPlusDet volume L)) := by
    simp_rw [μ,fredholmPlusDet_restrict_eq_columnIndicator volume (mP _)]
    apply tendsto_fredholmPlusDet_of_columnEnvelope volume _ L ?_ ir r₀
      (S := univ) (ae_of_all _ fun _ ↦ mem_univ _) ?_ ?_
    · exact Eventually.of_forall fun n ↦ (mK n).indicator ((mP n).preimage measurable_snd)
    · exact Eventually.of_forall fun n x _ y _ ↦ by
        by_cases hy : y ∈ P n
        · rw [indicator_of_mem hy]
          exact hr n x y
        · rw [indicator_of_notMem hy,norm_zero]
          exact r₀ _
    · intro x _ y _
      exact (hLim x y).congr' ((hP y).mono fun n hn ↦ (indicator_of_mem hn _).symm)
  have hA' := hPass (fun _ ↦ A) A (fun _ ↦ hA.measurable) ig g₀ (fun _ ↦ hg) (fun _ _ ↦ tendsto_const_nhds)
  have hB' := hPass (fun _ ↦ B) B (fun _ ↦ hB.measurable) ih h₀ (fun _ ↦ hh) (fun _ _ ↦ tendsto_const_nhds)
  have hW' := hPass W V (fun n ↦ measurable_fredholmProductKernel (μ n) hA.measurable hB.measurable)
    (ig.add ih |>.add (ih.const_mul c)) (fun x ↦ add_nonneg (add_nonneg (g₀ x) (h₀ x)) (mul_nonneg hc (h₀ x)))
    hW hV
  apply tendsto_nhds_unique hW'
  refine (hA'.mul hB').congr fun n ↦ ?_
  have : IsFiniteMeasure (μ n) := isFiniteMeasure_restrict.mpr (isCompact_Icc (a := -(n:ℝ)) (b := (n:ℝ))).measure_lt_top.ne
  exact (fredholmPlusDet_mul_of_compact_support (μ n) isCompact_Icc (ae_restrict_mem (mP n)) A B hA hB).symm

end HalfSpaceKPZ.Polymer
