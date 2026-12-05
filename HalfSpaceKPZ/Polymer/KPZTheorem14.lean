module

public import HalfSpaceKPZ.Polymer.KPZBlueprintTheorems
public import HalfSpaceKPZ.Polymer.ACQBackwardFredholmEquality

/-! # The three phases of Theorem 1.4 for the Robin SHE -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_jointlyMeasurable_phaseVersions
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∃ (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
      (F : ContinuousSHEVersion fullSHEKernelBound univ)
      (R' : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)),
      Measurable (Function.uncurry D.kernel) ∧ Measurable (Function.uncurry F.kernel) ∧
      (∀ α, Measurable (Function.uncurry (R' α).kernel)) ∧
      ∀ α, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, (R' α).kernel e ω = (R α).kernel e ω := by
  obtain ⟨D,mD,_,_⟩ := nonempty_continuousSHEVersion_dirichlet.some.exists_jointlyMeasurable
  obtain ⟨F,mF,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  choose R' mR' _ hR' using fun α ↦ (R α).exists_jointlyMeasurable
  exact ⟨D,F,R',mD,mF,mR',fun α ↦ (hR' α).mono fun _ h e ↦ (h e).symm⟩

private theorem phaseRobinHeight_ae_eq_of_versions {T β t c : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (ht : 0 < t)
    {R S : ContinuousSHEVersion (robinSHEKernelBound (phaseRobinParameter T β c)) (Ici 0)}
    (h : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, R.kernel e ω = S.kernel e ω) :
    phaseRobinHeight hT hβ ht R =ᵐ[whiteNoiseLaw] phaseRobinHeight hT hβ ht S := by
  filter_upwards [h] with ω hω
  unfold phaseRobinHeight
  rw [hω]

variable (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)

include hβ

/-- Theorem 1.4(a), the subcritical Tracy–Widom limit. -/
theorem theorem1_4a {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hsub : t < 4/c) :
    TendstoInDistribution
      (fun T : Ioi (0 : ℝ) ↦ phaseRobinHeight T.property (hβ₀ T) ht (R (phaseRobinParameter T (β T) c)))
      atTop (fun z : ℝ ↦ z*(t/2)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  obtain ⟨D,F,R',mD,mF,mR',hR'⟩ := exists_jointlyMeasurable_phaseVersions R
  exact (theorem1_4a_of_blueprintInputs D F R' mD mF mR' fullOriginSquareFiniteMixedLimit β hβ₀ hβ hc ht hsub).congr
    (fun T ↦ phaseRobinHeight_ae_eq_of_versions T.property (hβ₀ T) ht (hR' _)) EventuallyEq.rfl

/-- Theorem 1.4(b), the supercritical Gaussian limit and divergence. -/
theorem theorem1_4b {c t : ℝ} (hc : 0 < c) (hsuper : 4/c < t) :
    let ht : 0 < t := (div_pos (by norm_num) hc).trans hsuper
    let X (T : Ioi (0 : ℝ)) := phaseRobinHeight T.property (hβ₀ T) ht (R (phaseRobinParameter T (β T) c))
    TendstoInDistribution (fun T ω ↦ (X T ω-c/2*(c*t-4)*(β T)^2)/sqrt ((c*t-2)*β T))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) ∧
    ∀ M : ℝ, Tendsto (fun T ↦ whiteNoiseLaw {ω | X T ω ≤ M}) atTop (𝓝 0) := by
  obtain ⟨D,F,R',mD,mF,mR',hR'⟩ := exists_jointlyMeasurable_phaseVersions R
  obtain ⟨hNormal,hDiverges⟩ :=
    theorem1_4b_of_blueprintInputs D F R' mD mF mR' fullOriginSquareFiniteMixedLimit β hβ₀ hβ hc hsuper
  have ht : 0 < t := (div_pos (by norm_num) hc).trans hsuper
  have hR (T : Ioi (0:ℝ)) := phaseRobinHeight_ae_eq_of_versions T.property (hβ₀ T) ht
    (hR' (phaseRobinParameter T (β T) c))
  refine ⟨hNormal.congr (fun T ↦ (hR T).mono fun _ h ↦
    congrArg (fun x ↦ (x-c/2*(c*t-4)*(β T)^2)/sqrt ((c*t-2)*β T)) h) EventuallyEq.rfl,fun M ↦ ?_⟩
  refine (hDiverges M).congr fun T ↦ measure_congr ?_
  filter_upwards [hR T] with ω hω
  exact Iff.of_eq (congrArg (· ≤ M) hω)

/-- Theorem 1.4(c), the critical truncated normal law at moving times. -/
theorem theorem1_4c (t : Ioi (0 : ℝ) → ℝ) {c κ : ℝ} (hc : 0 < c)
    (hκ : Tendsto (fun T ↦ (β T)^(3/2:ℝ)*(t T-4/c)) atTop (𝓝 κ)) :
    (∀ᶠ T in atTop, 0 < t T) ∧
    TendstoInDistribution
      (fun T ω ↦ phaseRobinHeight T.property (hβ₀ T) (positivePhaseDuration_pos (t T))
          (R (phaseRobinParameter T (β T) c)) ω/sqrt (2*β T))
      atTop (fun g : ℝ ↦ max g 0) (fun _ ↦ whiteNoiseLaw) (gaussianReal (c^2*κ/(2*sqrt 2)) 1) := by
  obtain ⟨D,F,R',mD,mF,mR',hR'⟩ := exists_jointlyMeasurable_phaseVersions R
  obtain ⟨ht,hLimit⟩ :=
    theorem1_4c_of_blueprintInputs D F R' mD mF mR' fullOriginSquareFiniteMixedLimit β hβ₀ hβ t hc hκ
  refine ⟨ht,hLimit.congr (fun T ↦ ?_) EventuallyEq.rfl⟩
  filter_upwards [phaseRobinHeight_ae_eq_of_versions T.property (hβ₀ T) (positivePhaseDuration_pos (t T))
    (hR' (phaseRobinParameter T (β T) c))] with ω hω
  rw [hω]

end HalfSpaceKPZ.Polymer
