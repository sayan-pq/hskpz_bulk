module

public import HalfSpaceKPZ.Polymer.FredholmFiniteRank
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NoncommRing

/-! # Multiplicativity of the complex Fredholm determinant on finite atomic measures -/

noncomputable section

public section

open Finset MeasureTheory Matrix
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A finite sum of atoms, indexed by their underlying finite space. -/
@[expose] def fredholmAtomicMeasure {J : Type*} [Fintype J] [MeasurableSpace J]
    (w : J → ℝ≥0∞) : Measure J :=
  ∑ j, w j • Measure.dirac j

theorem isFiniteMeasure_fredholmAtomicMeasure {J : Type*} [Fintype J] [MeasurableSpace J]
    (w : J → ℝ≥0∞) (hw : ∀ j, w j ≠ ⊤) :
    IsFiniteMeasure (fredholmAtomicMeasure w) := by
  constructor
  simp [fredholmAtomicMeasure,ENNReal.sum_lt_top]
  exact fun j ↦ (hw j).lt_top

/-- Integration against weighted atoms, with the mass acting on the
complex integral by real scalar multiplication. -/
theorem integral_fredholmAtomicMeasure {J : Type*} [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] (w : J → ℝ≥0∞) (hw : ∀ j, w j ≠ ⊤)
    (f : J → ℂ) :
    (∫ x, f x ∂fredholmAtomicMeasure w) =
      ∑ j, ((w j).toReal:ℂ)*f j := by
  rw [fredholmAtomicMeasure,integral_finsetSum_measure
    (fun j _ ↦ (integrable_dirac eNorm_lt_top).smul_measure (hw j))]
  simp only [integral_smul_measure,integral_dirac,Complex.real_smul]

/-- On a finite weighted space the Fredholm series is the ordinary
determinant of identity plus the kernel matrix with weighted columns. -/
theorem fredholmPlusDet_finiteAtomic {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (w : J → ℝ≥0∞) (hw : ∀ j, w j ≠ ⊤) (K : J → J → ℂ) :
    fredholmPlusDet (fredholmAtomicMeasure w) K =
      (1+Matrix.of K * Matrix.diagonal (fun j ↦ ((w j).toReal:ℂ))).det := by
  let μ := fredholmAtomicMeasure w
  let _ : IsFiniteMeasure μ := isFiniteMeasure_fredholmAtomicMeasure w hw
  let f (i x : J) : ℂ := if i = x then 1 else 0
  let g (i y : J) : ℂ := K i y
  have hK : finiteRankKernel f g = K := by
    funext x y
    simp [finiteRankKernel,f,g,ite_mul]
  have hI (i j : J) : Integrable (fun z ↦ f i z*g j z) μ :=
    integrable_finsetSum_measure.mpr fun a _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure (hw a)
  have hM : finiteRankMatrix μ f g = Matrix.of K * Matrix.diagonal (fun j ↦ ((w j).toReal:ℂ)) := by
    ext i j
    change (∫ z, g i z*f j z ∂fredholmAtomicMeasure w) = _
    rw [integral_fredholmAtomicMeasure w hw,Matrix.mul_diagonal]
    simp [f,g,mul_ite,mul_comm]
  calc
    _ = fredholmPlusDet μ (finiteRankKernel f g) := congrArg (fredholmPlusDet μ) hK.symm
    _ = _ := by rw [fredholmPlusDet_finiteRankKernel μ f g hI,hM]

/-- The perturbation of the identity in the product of two integral
operators of the form identity plus a kernel. -/
@[expose] def fredholmProductKernel {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (A B : E → E → ℂ) (x z : E) : ℂ :=
  A x z+B x z+∫ y, A x y*B y z ∂μ

theorem fredholmPlusDet_mul_finiteAtomic {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (w : J → ℝ≥0∞) (hw : ∀ j, w j ≠ ⊤) (A B : J → J → ℂ) :
    fredholmPlusDet (fredholmAtomicMeasure w) (fredholmProductKernel (fredholmAtomicMeasure w) A B) =
      fredholmPlusDet (fredholmAtomicMeasure w) A * fredholmPlusDet (fredholmAtomicMeasure w) B := by
  let D : Matrix J J ℂ := Matrix.diagonal (fun j ↦ ((w j).toReal:ℂ))
  let P := Matrix.of A*D
  let Q := Matrix.of B*D
  let C := fredholmProductKernel (fredholmAtomicMeasure w) A B
  have hM : Matrix.of C*D = P+Q+P*Q := by
    ext i j
    unfold P Q D
    rw [Matrix.mul_diagonal,Matrix.add_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.mul_diagonal,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.of_apply,C,fredholmProductKernel,integral_fredholmAtomicMeasure w hw,
      add_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hPQ : (1+P)*(1+Q) = 1+(P+Q+P*Q) := by noncomm_ring
  rw [fredholmPlusDet_finiteAtomic w hw C,fredholmPlusDet_finiteAtomic w hw A,fredholmPlusDet_finiteAtomic w hw B]
  change (1+Matrix.of C*D).det = (1+P).det*(1+Q).det
  rw [hM,← hPQ,Matrix.det_mul]

/-- Every measure on a finite measurable space with measurable
singletons is the atomic measure with its singleton masses. -/
theorem fredholmAtomicMeasure_singletons {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure J) :
    fredholmAtomicMeasure (fun j ↦ μ {j}) = μ := by
  rw [fredholmAtomicMeasure,← Measure.sum_fintype,Measure.sum_smul_dirac]

theorem fredholmPlusDet_mul_finite {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [MeasurableSingletonClass J] (μ : Measure J) [IsFiniteMeasure μ]
    (A B : J → J → ℂ) :
    fredholmPlusDet μ (fredholmProductKernel μ A B) =
      fredholmPlusDet μ A*fredholmPlusDet μ B := by
  simpa only [fredholmAtomicMeasure_singletons] using
    fredholmPlusDet_mul_finiteAtomic (fun j ↦ μ {j}) (fun _ ↦ measure_ne_top _ _) A B

/-- Pulling a kernel on a finite space back by a measurable coordinate
map is equivalent to pushing the integration measure forward. -/
theorem fredholmPlusDet_pullback_finite {E J : Type*} [MeasurableSpace E]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure E) [IsFiniteMeasure μ] (q : E → J) (hq : Measurable q) (K : J → J → ℂ) :
    fredholmPlusDet μ (fun x y ↦ K (q x) (q y)) = fredholmPlusDet (μ.map q) K := by
  unfold fredholmPlusDet
  congr 1
  funext n
  unfold fredholmPlusTerm
  congr 1
  let F (x : Fin n → J) := (Matrix.of fun i j ↦ K (x i) (x j)).det
  let Q (x : Fin n → E) (i : Fin n) := q (x i)
  have mQ : Measurable Q := measurable_pi_iff.mpr (fun i ↦ hq.comp (measurable_pi_apply i))
  have hπ : (Measure.pi (fun _ : Fin n ↦ μ)).map Q =
      Measure.pi (fun _ : Fin n ↦ μ.map q) :=
    Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ) (f := fun _ ↦ q) (fun _ ↦ hq.aemeasurable)
  have mF : Measurable F := measurable_of_finite F
  change (∫ x : Fin n → E, F (Q x) ∂Measure.pi (fun _ ↦ μ)) =
    ∫ x : Fin n → J, F x ∂Measure.pi (fun _ ↦ μ.map q)
  rw [← hπ,integral_map mQ.aemeasurable mF.aestronglyMeasurable]

/-- Compression to finitely many cells gives the product identity on
the original measure space. The measure of a cell is its atomic weight. -/
theorem fredholmPlusDet_mul_pullback_finite {E J : Type*} [MeasurableSpace E]
    [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure E) [IsFiniteMeasure μ] (q : E → J) (hq : Measurable q) (A B : J → J → ℂ) :
    fredholmPlusDet μ
        (fredholmProductKernel μ (fun x y ↦ A (q x) (q y)) (fun x y ↦ B (q x) (q y))) =
      fredholmPlusDet μ (fun x y ↦ A (q x) (q y))*
        fredholmPlusDet μ (fun x y ↦ B (q x) (q y)) := by
  have hC : fredholmProductKernel μ (fun x y ↦ A (q x) (q y)) (fun x y ↦ B (q x) (q y)) =
      fun x z ↦ fredholmProductKernel (μ.map q) A B (q x) (q z) := by
    funext x z
    unfold fredholmProductKernel
    rw [integral_map hq.aemeasurable ((measurable_of_finite (fun y ↦ A (q x) y*B y (q z))).aestronglyMeasurable)]
  rw [hC,fredholmPlusDet_pullback_finite μ q hq
    (fredholmProductKernel (μ.map q) A B),fredholmPlusDet_mul_finite,
    fredholmPlusDet_pullback_finite μ q hq A,fredholmPlusDet_pullback_finite μ q hq B]

/-- The exact multiplicativity identity for an arbitrary measurable
finite-range endomorphism, as used for simple-function approximations. -/
theorem fredholmPlusDet_mul_finiteRange {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure E) [IsFiniteMeasure μ] (q : E → E) (hq : Measurable q)
    (hfinite : (Set.range q).Finite) (A B : E → E → ℂ) :
    fredholmPlusDet μ
        (fredholmProductKernel μ (fun x y ↦ A (q x) (q y)) (fun x y ↦ B (q x) (q y))) =
      fredholmPlusDet μ (fun x y ↦ A (q x) (q y))*
        fredholmPlusDet μ (fun x y ↦ B (q x) (q y)) := by
  classical
  let _ : Fintype (Set.range q) := hfinite.fintype
  let Q (x : E) : Set.range q := ⟨q x,Set.mem_range_self x⟩
  have hQ : Measurable Q := hq.subtype_mk
  exact fredholmPlusDet_mul_pullback_finite μ Q hQ
    (fun x y ↦ A x.val y.val) (fun x y ↦ B x.val y.val)

theorem fredholmPlusDet_mul_simpleFunc {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure E) [IsFiniteMeasure μ] (q : MeasureTheory.SimpleFunc E E) (A B : E → E → ℂ) :
    fredholmPlusDet μ
        (fredholmProductKernel μ (fun x y ↦ A (q x) (q y)) (fun x y ↦ B (q x) (q y))) =
      fredholmPlusDet μ (fun x y ↦ A (q x) (q y))*
        fredholmPlusDet μ (fun x y ↦ B (q x) (q y)) :=
  fredholmPlusDet_mul_finiteRange μ q q.measurable q.finite_range A B

end HalfSpaceKPZ.Polymer
