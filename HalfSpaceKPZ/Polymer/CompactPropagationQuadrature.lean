module

public import HalfSpaceKPZ.Polymer.FredholmCompactQuadrature

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Convolution powers under compact quadrature -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology
local infixr:25 " →ₛ " => SimpleFunc

namespace HalfSpaceKPZ.Polymer

/-- The (m+1)-step propagator of a scalar kernel. -/
@[expose] def kernelPropagation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => K
  | m+1 => fun x y ↦ ∫ z, K x z * kernelPropagation μ K m z y ∂μ

theorem measurable_kernelPropagation {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (K : X → X → ℝ) (mK : Measurable (Function.uncurry K)) (m : ℕ) :
    Measurable (Function.uncurry (kernelPropagation μ K m)) := by
  induction m with
  | zero => exact mK
  | succ m ih =>
    let P (v : (X × X) × X) : ℝ :=
      K v.1.1 v.2 * kernelPropagation μ K m v.2 v.1.2
    have hP : Measurable P :=
      (mK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk measurable_fst.snd))
    exact hP.stronglyMeasurable.integral_prod_right'.measurable

/-- Pulling back a kernel through a measure-preserving map preserves its
propagators. The map can identify points in the same quadrature cell. -/
theorem kernelPropagation_comp_of_measurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SigmaFinite ν]
    {f : X → Y} (hf : MeasurePreserving f μ ν) (K : Y → Y → ℝ)
    (mK : Measurable (Function.uncurry K)) (m : ℕ) (x y : X) :
    kernelPropagation μ (fun a b ↦ K (f a) (f b)) m x y =
      kernelPropagation ν K m (f x) (f y) := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    simp_rw [kernelPropagation, ih]
    let G (z : Y) := K (f x) z * kernelPropagation ν K m z (f y)
    have mG : Measurable G :=
      (mK.comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_kernelPropagation ν K mK m).comp (measurable_id.prodMk measurable_const))
    change (∫ z, G (f z) ∂μ) = ∫ z, G z ∂ν
    rw [← hf.map_eq, integral_map hf.measurable.aemeasurable mG.aestronglyMeasurable]

/-- A bound on the one-step kernel yields a bound on every fixed-step
propagator on the same support. -/
theorem norm_kernelPropagation_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set X} (hae : ∀ᵐ x ∂μ, x ∈ S)
    (K : X → X → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K x y‖ ≤ C) (m : ℕ) (x y : X) (hx : x ∈ S) (hy : y ∈ S) :
    ‖kernelPropagation μ K m x y‖ ≤ C*(C*μ.real univ)^m := by
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  induction m generalizing x y with
  | zero => simpa only [kernelPropagation, pow_zero, mul_one] using hK x hx y hy
  | succ m ih =>
    change ‖∫ z, K x z * kernelPropagation μ K m z y ∂μ‖ ≤ _
    have hDom : ∀ᵐ z ∂μ, ‖K x z * kernelPropagation μ K m z y‖ ≤ C*(C*(C*μ.real univ)^m) :=
      hae.mono fun z hz ↦ by
        rw [norm_mul]
        exact mul_le_mul (hK x hx z hz) (ih z y hz hy) (norm_nonneg _) hC
    calc
      _ ≤ (C*(C*(C*μ.real univ)^m))*μ.real univ := norm_integral_le_of_norm_le_const hDom
      _ = _ := by rw [pow_succ]; ring

private theorem tendsto_kernel_eval_of_compact {X : Type*} [TopologicalSpace X] {S : Set X}
    {K : X → X → ℝ} (hK : ContinuousOn (Function.uncurry K) (S ×ˢ S))
    {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    {xs ys : ℕ → X} (tx : Tendsto xs atTop (𝓝 x)) (ty : Tendsto ys atTop (𝓝 y))
    (sX : ∀ᶠ n in atTop, xs n ∈ S) (sY : ∀ᶠ n in atTop, ys n ∈ S) :
    Tendsto (fun n ↦ K (xs n) (ys n)) atTop (𝓝 (K x y)) := by
  have hPair : Tendsto (fun n ↦ (xs n,ys n)) atTop (𝓝[(S ×ˢ S)] (x,y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tx.prodMk_nhds ty,(sX.and sY).mono fun _ h ↦ h⟩
  exact (hK (x,y) ⟨hx,hy⟩).tendsto.comp hPair

/-- Compact quadrature propagates through every fixed number of convolution
steps, including when the two endpoint representatives themselves vary. -/
theorem tendsto_kernelPropagation_map_of_compact {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Set X} (hS : IsCompact S) (mS : MeasurableSet S) (hae : ∀ᵐ x ∂μ, x ∈ S)
    (q : ℕ → (X →ₛ X)) (hq : ∀ n x, x ∈ S → q n x ∈ S)
    (hlim : ∀ x ∈ S, Tendsto (fun n ↦ q n x) atTop (𝓝 x))
    (K : X → X → ℝ) (mK : Measurable (Function.uncurry K))
    (hK : ContinuousOn (Function.uncurry K) (S ×ˢ S))
    (m : ℕ) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    {xs ys : ℕ → X} (tx : Tendsto xs atTop (𝓝 x)) (ty : Tendsto ys atTop (𝓝 y))
    (sX : ∀ᶠ n in atTop, xs n ∈ S) (sY : ∀ᶠ n in atTop, ys n ∈ S) :
    Tendsto (fun n ↦ kernelPropagation (μ.map (q n)) K m (xs n) (ys n)) atTop
      (𝓝 (kernelPropagation μ K m x y)) := by
  let ν (n : ℕ) := μ.map (q n)
  have hν (n : ℕ) : ν n .univ = μ .univ := by
    change (μ.map (q n)) .univ = μ .univ
    rw [Measure.map_apply (q n).measurable MeasurableSet.univ, preimage_univ]
  have hSupp (n : ℕ) : ∀ᵐ z ∂ν n, z ∈ S :=
    (ae_map_iff (q n).measurable.aemeasurable mS).mpr (hae.mono fun z hz ↦ hq n z hz)
  obtain ⟨D,hD⟩ := (hS.prod hS).exists_bound_of_continuousOn hK
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCbd (a : X) (ha : a ∈ S) (b : X) (hb : b ∈ S) : ‖K a b‖ ≤ C :=
    (hD (a,b) ⟨ha,hb⟩).trans (le_max_left _ _)
  induction m generalizing x y xs ys with
  | zero => exact tendsto_kernel_eval_of_compact hK hx hy tx ty sX sY
  | succ m ih =>
    let F (n : ℕ) (z : X) :=
      K (xs n) (q n z) * kernelPropagation (ν n) K m (q n z) (ys n)
    let G (z : X) := K x z * kernelPropagation μ K m z y
    have mF (n : ℕ) : Measurable (F n) :=
      (mK.comp (measurable_const.prodMk (q n).measurable)).mul
        ((measurable_kernelPropagation (ν n) K mK m).comp ((q n).measurable.prodMk measurable_const))
    have hEq (n : ℕ) : kernelPropagation (ν n) K (m+1) (xs n) (ys n) = ∫ z, F n z ∂μ := by
      change (∫ z, K (xs n) z * kernelPropagation (ν n) K m z (ys n) ∂ν n) = _
      exact integral_map (q n).measurable.aemeasurable
        ((mK.comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_kernelPropagation (ν n) K mK m).comp
            (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    change Tendsto (fun n ↦ kernelPropagation (ν n) K (m+1) (xs n) (ys n))
      atTop (𝓝 (kernelPropagation μ K (m+1) x y))
    rw [funext hEq]
    change Tendsto (fun n ↦ ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, G z ∂μ))
    let B : ℝ := C*(C*(C*μ.real univ)^m)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      (Eventually.of_forall fun n ↦ (mF n).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [sX,sY] with n hnX hnY
      filter_upwards [hae] with z hz
      have hP := norm_kernelPropagation_le (ν n) (hSupp n) K hC hCbd m (q n z) (ys n)
        (hq n z hz) hnY
      simp only [Measure.real, hν] at hP
      change ‖K (xs n) (q n z) * kernelPropagation (ν n) K m (q n z) (ys n)‖ ≤ B
      rw [norm_mul]
      exact mul_le_mul (hCbd (xs n) hnX (q n z) (hq n z hz)) hP (norm_nonneg _) hC
    · filter_upwards [hae] with z hz
      have sZ : ∀ᶠ n in atTop, q n z ∈ S := Eventually.of_forall fun n ↦ hq n z hz
      exact (tendsto_kernel_eval_of_compact hK hx hz tx (hlim z hz) sX sZ).mul
        (ih hz hy (hlim z hz) ty sZ sY)

/-- On finite weighted atoms, a convolution propagator gives exactly the
corresponding power of the column-weighted matrix. -/
theorem kernelPropagation_finite_atomic {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [MeasurableSingletonClass J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (K : J → J → ℝ) (m : ℕ) :
    Matrix.of (kernelPropagation (∑ j : J, ENNReal.ofReal (w j) • Measure.dirac j) K m) *
      Matrix.diagonal w = (Matrix.of K * Matrix.diagonal w)^(m+1) := by
  let μ : Measure J := ∑ j : J, ENNReal.ofReal (w j) • Measure.dirac j
  let B := Matrix.of K * Matrix.diagonal w
  change Matrix.of (kernelPropagation μ K m) * Matrix.diagonal w = B^(m+1)
  induction m with
  | zero => simp [kernelPropagation,B]
  | succ m ih =>
    rw [pow_succ', ← ih]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.of_apply, kernelPropagation]
    change (∫ z, K i z * kernelPropagation μ K m z j
        ∂(∑ a : J, ENNReal.ofReal (w a) • Measure.dirac a)) * w j = _
    rw [integral_finite_atomic w hw, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    simp only [B, Matrix.mul_diagonal, Matrix.of_apply]
    ring

end HalfSpaceKPZ.Polymer
