import AggarwalHuang.HermitianBrownianNativeGrid
import AggarwalHuang.HermitianBrownianStrictGridLawExt
import AggarwalHuang.FiniteTensorMeasure

/-!
# Existence and uniqueness of the continuous native Dyson process law

The native transition kernels specify all finite ordered-time tensor
expectations, including the deterministic initial state. Independent
Hermitian Brownian coordinates construct a continuous process with these
expectations. Finite tensor tests and dense evaluations identify its
complete path law uniquely.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction

noncomputable section

def IsDysonBrownianPathLaw {n : ℕ} {T : ℝ} (hT : 0 < T) (x : closedChamber n)
    (μ : Measure (HermitianBrownianEigenPath n)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (m : ℕ) (u : Fin (m+1) → UnitTime) (hu : StrictMono (fun j => (u j:ℝ))),
      u 0=unitTimeZero → ∀ g : Fin (m+1) → ((Fin n → ℝ) →ᵇ ℝ),
      (∫ p,∏ i,g i (p (u i)) ∂μ)=
        g 0 x.val * dysonNativeTensorTest (List.ofFn (fun i : Fin m =>
          ((⟨T*((u i.succ:ℝ)-(u i.castSucc:ℝ)),
            mul_pos hT (sub_pos.mpr (hu (Fin.castSucc_lt_succ i)))⟩ : {t : ℝ // 0 < t}),g i.succ))) x.val

theorem isDysonBrownianPathLaw_hermitianBrownianEigenMeasure {n : ℕ} {T : ℝ}
    (hT : 0 < T) (x : closedChamber n) :
    IsDysonBrownianPathLaw hT x (hermitianBrownianEigenMeasure T x) :=
  ⟨inferInstance,fun _ u hu hStart g =>
    integral_hermitianBrownian_fullGrid_tensor_eq_native hT x u hu hStart g⟩

theorem IsDysonBrownianPathLaw.unique {n : ℕ} {T : ℝ} {hT : 0 < T} {x : closedChamber n}
    {μ ν : Measure (HermitianBrownianEigenPath n)}
    (hμ : IsDysonBrownianPathLaw hT x μ) (hν : IsDysonBrownianPathLaw hT x ν) : μ=ν := by
  haveI : IsProbabilityMeasure μ := hμ.1
  haveI : IsProbabilityMeasure ν := hν.1
  apply hermitianBrownianEigenPath_measure_ext_strict_zero_mesh
  intro m u hu hStart
  let E := fun p : HermitianBrownianEigenPath n => fun i => p (u i)
  have hE : Measurable E := measurable_pi_lambda _ (fun i => (continuous_eval_const (u i)).measurable)
  apply measure_eq_of_finite_tensor
  intro g
  let F := fun z : Fin (m+1) → Fin n → ℝ => ∏ i,g i (z i)
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    (g i).continuous.measurable.comp (measurable_pi_apply i)
  change (∫ z,F z ∂μ.map E)=(∫ z,F z ∂ν.map E)
  rw [integral_map hE.aemeasurable hF.aestronglyMeasurable,
    integral_map hE.aemeasurable hF.aestronglyMeasurable]
  exact (hμ.2 m u hu hStart g).trans (hν.2 m u hu hStart g).symm

theorem isDysonBrownianPathLaw_iff {n : ℕ} {T : ℝ} (hT : 0 < T) (x : closedChamber n)
    (μ : Measure (HermitianBrownianEigenPath n)) :
    IsDysonBrownianPathLaw hT x μ ↔ μ=hermitianBrownianEigenMeasure T x := by
  constructor
  · intro hμ
    exact hμ.unique (isDysonBrownianPathLaw_hermitianBrownianEigenMeasure hT x)
  · rintro rfl
    exact isDysonBrownianPathLaw_hermitianBrownianEigenMeasure hT x

theorem exists_unique_dysonBrownianPathLaw {n : ℕ} {T : ℝ} (hT : 0 < T) (x : closedChamber n) :
    ∃! μ : Measure (HermitianBrownianEigenPath n),IsDysonBrownianPathLaw hT x μ :=
  ⟨hermitianBrownianEigenMeasure T x,isDysonBrownianPathLaw_hermitianBrownianEigenMeasure hT x,
    fun _ hμ => hμ.unique (isDysonBrownianPathLaw_hermitianBrownianEigenMeasure hT x)⟩

theorem IsDysonBrownianPathLaw.initial_ae {n : ℕ} {T : ℝ} {hT : 0 < T} {x : closedChamber n}
    {μ : Measure (HermitianBrownianEigenPath n)} (hμ : IsDysonBrownianPathLaw hT x μ) :
    ∀ᵐ p ∂μ,p unitTimeZero=x.val := by
  rw [(isDysonBrownianPathLaw_iff hT x μ).mp hμ]
  exact hermitianBrownianEigenMeasure_initial_ae T x

theorem IsDysonBrownianPathLaw.ordered_ae {n : ℕ} {T : ℝ} {hT : 0 < T} {x : closedChamber n}
    {μ : Measure (HermitianBrownianEigenPath n)} (hμ : IsDysonBrownianPathLaw hT x μ) :
    ∀ᵐ p ∂μ,∀ u : UnitTime,Monotone (p u) := by
  rw [(isDysonBrownianPathLaw_iff hT x μ).mp hμ]
  exact hermitianBrownianEigenMeasure_ordered_ae T x

theorem IsDysonBrownianPathLaw.map_eval {n : ℕ} {T : ℝ} {hT : 0 < T} {x : closedChamber n}
    {μ : Measure (HermitianBrownianEigenPath n)} (hμ : IsDysonBrownianPathLaw hT x μ)
    (u : UnitTime) :
    μ.map (fun p => p u)=if 0 < (u:ℝ) then dysonMotionMeasure (T*(u:ℝ)) x else Measure.dirac x.val := by
  rw [(isDysonBrownianPathLaw_iff hT x μ).mp hμ]
  exact hermitianBrownianEigenMeasure_map_eval_including_zero hT x u

end
end AggarwalHuang
