module

public import HalfSpaceKPZ.Polymer.JointPolymerLimit
import HalfSpaceKPZ.Polymer.LatticeCrossing
import Mathlib.Probability.Independence.InfinitePi

/-! # Time reversal of the common lattice environment -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- Spatial position is fixed and walk time changes sign. -/
@[expose] def reversePolymerSite (p : Site) : Site := (-p.2,-p.1)

@[simp] theorem reversePolymerSite_reverse (p : Site) :
    reversePolymerSite (reversePolymerSite p) = p := by simp [reversePolymerSite]

@[simp] theorem position_reversePolymerSite (p : Site) :
    position (reversePolymerSite p) = position p := by unfold reversePolymerSite position; ring

@[simp] theorem time_reversePolymerSite (p : Site) :
    time (reversePolymerSite p) = -time p := by unfold reversePolymerSite time; ring

/-- The time-reflected lattice endpoint stays on the same parity grid. -/
@[expose] def reversePolymerEvenSite (p : EvenSite) : EvenSite :=
  ⟨reversePolymerSite p,by simpa only [position_reversePolymerSite] using p.property⟩

private def reverseEnvironmentIndex : (Site ⊕ ℤ) ≃ (Site ⊕ ℤ) :=
  Equiv.sumCongr
    ⟨reversePolymerSite,reversePolymerSite,reversePolymerSite_reverse,reversePolymerSite_reverse⟩
    ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩

private noncomputable def reverseEnvironmentCoordinate (i : Site ⊕ ℤ) :
    EnvironmentCoordinate (reverseEnvironmentIndex i) → EnvironmentCoordinate i := by
  cases i
  · exact id
  · exact id

/-- Time reversal permutes the bulk coordinates and reverses the diagonal
uniforms, so the same transformation works for every Robin parameter. -/
noncomputable def reversePolymerEnvironment (ω : Environment) : Environment :=
  fun i ↦ reverseEnvironmentCoordinate i (ω (reverseEnvironmentIndex i))

@[simp] theorem bulkWeight_reversePolymerEnvironment (ω : Environment) (p : Site) :
    bulkWeight (reversePolymerEnvironment ω) p = bulkWeight ω (reversePolymerSite p) := by
  unfold bulkWeight reversePolymerEnvironment reverseEnvironmentCoordinate reverseEnvironmentIndex
  rfl

theorem measurable_reversePolymerEnvironment : Measurable reversePolymerEnvironment := by
  refine Measurable.of_eval fun i ↦ ?_
  cases i with
  | inl p => exact measurable_pi_apply (Sum.inl (reversePolymerSite p) : Site ⊕ ℤ)
  | inr j => exact measurable_pi_apply (Sum.inr (-j) : Site ⊕ ℤ)

@[simp] theorem boundaryWeight_reversePolymerEnvironment (θ α : ℝ) (ω : Environment) (j : ℤ) :
    boundaryWeight θ α (reversePolymerEnvironment ω) j = boundaryWeight θ α ω (-j) := by
  apply boundaryWeight_eq_of_uniform_eq
  unfold reversePolymerEnvironment reverseEnvironmentCoordinate reverseEnvironmentIndex
  rfl

/-- Reversing time preserves the probability law of the common environment. -/
theorem measurePreserving_reversePolymerEnvironment {θ : ℝ} (hθ : 0 < θ) :
    MeasurePreserving reversePolymerEnvironment (environmentLaw θ) (environmentLaw θ) := by
  let μ := environmentLaw θ
  have hInd := iIndepFun_environment_coordinates hθ
  have hPerm : iIndepFun (fun i ω ↦ reversePolymerEnvironment ω i) μ :=
    (hInd.precomp reverseEnvironmentIndex.injective).comp reverseEnvironmentCoordinate
      (fun i ↦ by cases i <;> exact measurable_id)
  have hLaw := hPerm.map_fun_eq_infinitePi_map (fun i ↦
    (measurable_pi_apply i).comp measurable_reversePolymerEnvironment)
  change μ.map reversePolymerEnvironment = _ at hLaw
  have hOrig := hInd.map_fun_eq_infinitePi_map (fun i ↦ measurable_pi_apply i)
  change μ.map id = _ at hOrig
  rw [Measure.map_id] at hOrig
  refine ⟨measurable_reversePolymerEnvironment,?_⟩
  change μ.map reversePolymerEnvironment = μ
  rw [hLaw]
  apply Eq.trans _ hOrig.symm
  congr 1
  funext i
  cases i with
  | inl p =>
    change μ.map (fun ω ↦ bulkWeight ω (reversePolymerSite p)) = μ.map (fun ω ↦ bulkWeight ω p)
    rw [map_environment_bulkWeight hθ,map_environment_bulkWeight hθ]
  | inr j =>
    change μ.map (fun ω ↦ ω (.inr (-j))) = μ.map (fun ω ↦ ω (.inr j))
    rw [map_environment_diagonal_uniform hθ,map_environment_diagonal_uniform hθ]

/-- Reversing time exchanges the two endpoints of the actual normalized
partition, with the same transformation of the environment in all models. -/
theorem normalizedLogGammaPartition_reverse_time (N : ℕ) (kind : WalkKind) (α : ℝ)
    (p q : EvenSite) (ω : Environment) :
    normalizedLogGammaPartition N kind α (reversePolymerEvenSite q) (reversePolymerEvenSite p)
      (reversePolymerEnvironment ω) = normalizedLogGammaPartition N kind α p q ω := by
  let w : Site → ℝ := match kind with
    | .full => bulkWeight ω
    | .killed => dirichletWeights (bulkWeight ω)
    | .reflected => halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)
  let w' : Site → ℝ := match kind with
    | .full => bulkWeight (reversePolymerEnvironment ω)
    | .killed => dirichletWeights (bulkWeight (reversePolymerEnvironment ω))
    | .reflected => halfWeights (bulkWeight (reversePolymerEnvironment ω))
        (boundaryWeight (latticeTheta N) α (reversePolymerEnvironment ω))
  have hW : w' = w ∘ reversePolymerSite := by
    funext r
    cases kind with
    | full => exact bulkWeight_reversePolymerEnvironment ω r
    | killed =>
      dsimp only [w,w',Function.comp_apply,dirichletWeights,halfWeights,reversePolymerSite]
      simp [neg_lt_neg_iff,neg_inj,reversePolymerSite]
    | reflected =>
      dsimp only [w,w',Function.comp_apply,halfWeights,reversePolymerSite]
      simp only [neg_lt_neg_iff,neg_inj,@eq_comm ℤ r.2 r.1,bulkWeight_reversePolymerEnvironment,
        boundaryWeight_reversePolymerEnvironment,reversePolymerSite]
      split_ifs with hh hdiag
      · rfl
      · rw [hdiag]
      · rfl
  have hSteps : stepCount (reversePolymerEvenSite q) (reversePolymerEvenSite p) = stepCount p q := by
    change stepCount (reversePolymerSite q) (reversePolymerSite p) = _
    simp only [stepCount,time_reversePolymerSite]
    congr 1
    ring
  change (N:ℝ)^(stepCount (reversePolymerEvenSite q) (reversePolymerEvenSite p)/2+1)*
    partition w' (reversePolymerSite q) (reversePolymerSite p) = _
  rw [hSteps,hW]
  exact congrArg (fun x : ℝ ↦ (N:ℝ)^(stepCount p q/2+1)*x) (partition_reverse_time w p q)

end HalfSpaceKPZ.Polymer
