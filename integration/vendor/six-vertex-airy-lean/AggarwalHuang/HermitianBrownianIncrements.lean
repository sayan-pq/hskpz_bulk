import AggarwalHuang.HermitianBrownianPathInitial
import SixVertexJams.BrownianMeshIncrements
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Exact independent matrix increments on every finite Brownian mesh

The constructed scalar Brownian law has independent Gaussian mesh
increments.  Finite product and transposition identities lift this
to the actual Hermitian coordinate drivers, including arbitrary
nondecreasing meshes and the square-root horizon scaling.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology NNReal

noncomputable section

theorem measurePreserving_uncurry_finite_probability_pi
    {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → J → Measure ℝ) [∀ i j,IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry I J ℝ).symm
      (Measure.pi (fun i => Measure.pi (μ i))) (Measure.pi (fun p : I × J => μ p.1 p.2)) := by
  let e := MeasurableEquiv.curry I J ℝ
  refine ⟨e.symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [e.symm.map_apply]
  have he : e.symm ⁻¹' univ.pi s=univ.pi (fun i : I => univ.pi (fun j : J => s (i,j))) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,e,MeasurableEquiv.coe_curry_symm,Function.uncurry]
    exact ⟨fun h i j => h (i,j),fun h p => h p.1 p.2⟩
  rw [he]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : I × J => μ p.1 p.2 (s p))).symm

theorem finite_probability_pi_transpose_map
    {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → J → Measure ℝ) [∀ i j,IsProbabilityMeasure (μ i j)] :
    (Measure.pi (fun i => Measure.pi (μ i))).map (fun z : I → J → ℝ => fun j i => z i j) =
      Measure.pi (fun j => Measure.pi (fun i => μ i j)) := by
  let e₁ := MeasurableEquiv.curry I J ℝ
  let e₂ := MeasurableEquiv.curry J I ℝ
  let e := MeasurableEquiv.piCongrLeft (fun _ : J × I => ℝ) (Equiv.prodComm I J)
  have h₁ := measurePreserving_uncurry_finite_probability_pi μ
  have h₂ := measurePreserving_uncurry_finite_probability_pi (fun j i => μ i j)
  have hSwap : MeasurePreserving e (Measure.pi (fun p : I × J => μ p.1 p.2))
      (Measure.pi (fun p : J × I => μ p.2 p.1)) := by
    exact measurePreserving_piCongrLeft (fun p : J × I => μ p.2 p.1) (Equiv.prodComm I J)
  have h := ((h₂.symm e₂.symm).comp hSwap).comp h₁
  exact h.map_eq

theorem gaussianReal_map_sqrt_mul {T v : ℝ} (hT : 0 ≤ T) (hv : 0 ≤ v) :
    (gaussianReal 0 v.toNNReal).map (fun r : ℝ => Real.sqrt T*r)=
      gaussianReal 0 (T*v).toNNReal := by
  rw [gaussianReal_map_const_mul,mul_zero]
  apply congrArg (gaussianReal 0)
  apply NNReal.eq
  simp only [NNReal.coe_mul,Real.coe_toNNReal _ hv,
    Real.coe_toNNReal _ (mul_nonneg hT hv),Real.sq_sqrt hT]
  rfl

theorem brownianUnitMeasure_scaled_meshIncrements {m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : Fin (m+1) → UnitTime) (hu : Monotone (fun j => (u j:ℝ))) :
    brownianUnitMeasure.map (fun p : UnitPath => fun i : Fin m => Real.sqrt T*meshIncrements u p i)=
      Measure.pi (fun i : Fin m => gaussianReal 0
        (T*((u i.succ:ℝ)-(u i.castSucc:ℝ))).toNNReal) := by
  let S : (Fin m → ℝ) → (Fin m → ℝ) := fun z i => Real.sqrt T*z i
  have hS : Measurable S := by unfold S; fun_prop
  have hEq : (fun p : UnitPath => fun i : Fin m => Real.sqrt T*meshIncrements u p i)=
      S ∘ meshIncrements u := rfl
  rw [hEq,←Measure.map_map hS (continuous_meshIncrements u).measurable,
    brownianUnitMeasure_meshIncrements u hu]
  change (Measure.pi _).map (fun z i => Real.sqrt T*z i)=_
  have hMult : Measurable (fun r : ℝ => Real.sqrt T*r) := measurable_const.mul measurable_id
  rw [Measure.pi_map_pi (fun _ : Fin m => hMult.aemeasurable)]
  apply congrArg Measure.pi
  funext i
  exact gaussianReal_map_sqrt_mul hT (sub_nonneg.mpr (hu (by
    change i.val ≤ i.val+1
    omega)))

def hermitianBrownianMeshIncrements {n m : ℕ} (T : ℝ) (u : Fin (m+1) → UnitTime)
    (f : HermitianBrownianDrivers n) (i : Fin m) : HermitianCoordinates n :=
  fun j => Real.sqrt T*meshIncrements u (f j) i

theorem continuous_hermitianBrownianMeshIncrements {n m : ℕ} (T : ℝ)
    (u : Fin (m+1) → UnitTime) : Continuous (hermitianBrownianMeshIncrements (n := n) T u) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_const.mul (((continuous_apply i).comp (continuous_meshIncrements u)).comp (continuous_apply j))

/-- All consecutive actual Hermitian increments are independent
Gaussian coordinate vectors with the correct physical variances. -/
theorem hermitianBrownianMeshIncrements_map {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : Fin (m+1) → UnitTime) (hu : Monotone (fun j => (u j:ℝ))) :
    (hermitianBrownianDriverMeasure n).map (hermitianBrownianMeshIncrements T u)=
      Measure.pi (fun i : Fin m => gaussianCoordinateMeasure (HermitianCoordinate n)
        (T*((u i.succ:ℝ)-(u i.castSucc:ℝ)))) := by
  let A : HermitianBrownianDrivers n → (HermitianCoordinate n → Fin m → ℝ) :=
    fun f j i => Real.sqrt T*meshIncrements u (f j) i
  let R : (HermitianCoordinate n → Fin m → ℝ) → (Fin m → HermitianCoordinate n → ℝ) :=
    fun z i j => z j i
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro j
    exact ((continuous_meshIncrements u).comp (continuous_apply j) |>.const_smul (Real.sqrt T)).measurable
  have hR : Measurable R := by unfold R; fun_prop
  have hEq : hermitianBrownianMeshIncrements (n := n) T u=R ∘ A := rfl
  have hLaw : (hermitianBrownianDriverMeasure n).map A=
      Measure.pi (fun _ : HermitianCoordinate n => Measure.pi (fun i : Fin m =>
        gaussianReal 0 (T*((u i.succ:ℝ)-(u i.castSucc:ℝ))).toNNReal)) := by
    unfold hermitianBrownianDriverMeasure
    change (Measure.pi _).map (fun f j => fun i : Fin m => Real.sqrt T*meshIncrements u (f j) i)=_
    have hSample : Measurable (fun p : UnitPath => fun i : Fin m => Real.sqrt T*meshIncrements u p i) := by
      apply Continuous.measurable
      exact continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp (continuous_meshIncrements u))
    rw [Measure.pi_map_pi (fun _ : HermitianCoordinate n => hSample.aemeasurable)]
    simp only [brownianUnitMeasure_scaled_meshIncrements hT u hu]
  rw [hEq,←Measure.map_map hR hA,hLaw]
  exact finite_probability_pi_transpose_map
    (fun _ : HermitianCoordinate n => fun i : Fin m =>
      gaussianReal 0 (T*((u i.succ:ℝ)-(u i.castSucc:ℝ))).toNNReal)

end
end AggarwalHuang
