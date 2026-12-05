module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckVandermonde
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Probability.Kernel.WithDensity

/-! # Finite observation laws of the noncolliding OU chain -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem measurableSet_injective_configuration (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | Function.Injective x} := by
  classical
  let A (i j : Fin n) : Set (Fin n → ℝ) := if i = j then univ else {x | x i ≠ x j}
  have h : {x : Fin n → ℝ | Function.Injective x} = ⋂ i, ⋂ j, A i j := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx i j
      by_cases he : i = j
      · simp [A, he]
      · simpa [A, he] using hx.ne he
    · intro hx i j hij
      by_contra he
      exact (by simpa [A, he] using hx i j : x i ≠ x j) hij
  rw [h]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases he : i = j
  · simp [A, he]
  · simp only [A, he, ↓reduceIte]
    change MeasurableSet ({x : Fin n → ℝ | x i = x j}ᶜ : Set (Fin n → ℝ))
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private theorem continuous_vandermonde_det (n : ℕ) :
    Continuous (fun x : Fin n → ℝ ↦ (Matrix.vandermonde x).det) := by
  apply Continuous.matrix_det
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun x : Fin n → ℝ ↦ (x i)^j.val
    fun_prop

theorem measurable_noncollidingOUTransitionDensity (n : ℕ) (r : ℝ) :
    Measurable (Function.uncurry (noncollidingOUTransitionDensity (n := n) r)) := by
  let X := Fin n → ℝ
  have hA : Continuous (fun x : X × X ↦
      (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x.1 i) (x.2 j)).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ by
      change Continuous fun x : X × X ↦ ornsteinUhlenbeckKernel r (x.1 i) (x.2 j)
      unfold ornsteinUhlenbeckKernel
      fun_prop
  have hx := (continuous_vandermonde_det n).comp (continuous_fst : Continuous (Prod.fst : X × X → X))
  have hy := (continuous_vandermonde_det n).comp (continuous_snd : Continuous (Prod.snd : X × X → X))
  change Measurable (fun p : X × X ↦ noncollidingOUTransitionDensity r p.1 p.2)
  unfold noncollidingOUTransitionDensity
  exact ((hA.mul hy).mul hx).measurable.div ((hx.pow 2).mul_const _ |>.const_mul _).measurable

/-- The measurable noncolliding OU transition on labelled configurations. -/
def noncollidingOUKernel (n : ℕ) (r : ℝ) : Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  by
    classical
    exact Kernel.piecewise (measurableSet_injective_configuration n)
      ((Kernel.const _ (Measure.pi (fun _ ↦ volume))).withDensity
        (fun x y ↦ ENNReal.ofReal (noncollidingOUTransitionDensity r x y))) Kernel.id

theorem noncollidingOUKernel_apply_of_injective {n : ℕ} (r : ℝ)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    noncollidingOUKernel n r x = noncollidingOUTransition r x := by
  have h : x ∈ {x : Fin n → ℝ | Function.Injective x} := hx
  simp only [noncollidingOUKernel, Kernel.piecewise_apply, h, ↓reduceIte]
  rw [Kernel.withDensity_apply]
  · rfl
  · exact (measurable_noncollidingOUTransitionDensity n r).ennreal_ofReal

/-- The transition fixes a configuration with repeated labels. -/
theorem noncollidingOUKernel_apply_of_noninjective {n : ℕ} (r : ℝ)
    (x : Fin n → ℝ) (hx : ¬ Function.Injective x) :
    noncollidingOUKernel n r x = Measure.dirac x := by
  have h : x ∉ {x : Fin n → ℝ | Function.Injective x} := hx
  simp only [noncollidingOUKernel,Kernel.piecewise_apply,h,ite_false,Kernel.id_apply]

theorem isMarkovKernel_noncollidingOUKernel (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    IsMarkovKernel (noncollidingOUKernel n r) := by
  classical
  constructor
  intro x
  by_cases hx : Function.Injective x
  · rw [noncollidingOUKernel_apply_of_injective r x hx]
    exact isProbabilityMeasure_noncollidingOUTransition hr hr' x hx
  · have h : x ∉ {x : Fin n → ℝ | Function.Injective x} := hx
    simp only [noncollidingOUKernel, Kernel.piecewise_apply, h, ↓reduceIte]
    infer_instance

/-- The labelled OU chain started in the finite Gaussian unitary eigenvalue law. -/
@[expose] def noncollidingOUChain (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) : Measure (ℕ → Fin n → ℝ) :=
  let κ (j : ℕ) : Kernel (↥(Finset.Iic j) → Fin n → ℝ) (Fin n → ℝ) :=
    (noncollidingOUKernel n (r j)).comap (fun x ↦ x ⟨j, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
  letI (j : ℕ) : IsMarkovKernel (κ j) :=
    haveI := isMarkovKernel_noncollidingOUKernel n (r j).property.1 (r j).property.2
    inferInstance
  Kernel.trajMeasure (noncollidingOUStationaryLaw n) κ

instance (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) : IsProbabilityMeasure (noncollidingOUChain n r) := by
  unfold noncollidingOUChain
  infer_instance

/-- The largest particle in a nonempty labelled configuration. -/
@[expose] def configurationMaximum {n : ℕ} (x : Fin (n+1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

@[fun_prop] theorem measurable_configurationMaximum (n : ℕ) :
    Measurable (configurationMaximum (n := n)) := by
  have hm := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (n+1)))) Finset.univ_nonempty
    (fun i _ ↦ measurable_pi_apply (X := fun _ : Fin (n+1) ↦ ℝ) i)
  convert hm using 1
  funext x
  rw [Finset.sup'_apply]
  rfl

theorem configurationMaximum_le_iff {n : ℕ} (x : Fin (n+1) → ℝ) (b : ℝ) :
    configurationMaximum x ≤ b ↔ ∀ i, x i ≤ b := by
  simp [configurationMaximum, Finset.sup'_le_iff]

/-- The joint law of the largest particles at finitely many integer
observations, after deterministic scaling of each value. -/
@[expose] def noncollidingOUMaximaLaw (n : ℕ) {k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (times : Fin k → ℕ) (shift scale : ℝ) : Measure (Fin k → ℝ) :=
  (noncollidingOUChain (n+1) r).map (fun x i ↦ scale * (configurationMaximum (x (times i)) - shift))

instance (n : ℕ) {k : ℕ} (r : ℕ → Ioo (0:ℝ) 1) (times : Fin k → ℕ) (shift scale : ℝ) :
    IsProbabilityMeasure (noncollidingOUMaximaLaw n r times shift scale) := by
  unfold noncollidingOUMaximaLaw
  have hm : Measurable (fun (x : ℕ → Fin (n+1) → ℝ) i ↦
      scale * (configurationMaximum (x (times i)) - shift)) :=
    Measurable.of_eval fun i ↦
      (((measurable_configurationMaximum n).comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ Fin (n+1) → ℝ) (times i))).sub_const _).const_mul _
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

end HalfSpaceKPZ.Polymer
