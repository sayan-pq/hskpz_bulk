import AggarwalHuang.HermitianBrownianNativeGrid
import AggarwalHuang.CompactSourceMixtureLimit

/-!
# Native Dyson transition semigroup

The actual two-step Gaussian matrix process gives Chapman--Kolmogorov
for the native Dyson transition, including coincident initial sources.
-/

namespace AggarwalHuang

open MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction

noncomputable section

theorem dysonMotionTransitionTest_semigroup {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : closedChamber n) (g : (Fin n → ℝ) →ᵇ ℝ) :
    dysonMotionTransitionTest hs (dysonMotionTransitionTest ht g) x.val=
      dysonMotionTransitionTest (add_pos hs ht) g x.val := by
  let v : UnitTime := ⟨s/(s+t),⟨(div_pos hs (add_pos hs ht)).le,
    (div_lt_one (add_pos hs ht)).mpr (by linarith) |>.le⟩⟩
  let u : Fin 3 → UnitTime := ![unitTimeZero,v,unitTimeOne]
  have hu : StrictMono (fun i => (u i:ℝ)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact div_pos hs (add_pos hs ht)
    · exact (div_lt_one (add_pos hs ht)).mpr (by linarith)
  have h₁ : (s+t)*((u (1:Fin 3):ℝ)-(u (0:Fin 3):ℝ))=s := by
    change (s+t)*(s/(s+t)-0)=s
    field_simp [(add_pos hs ht).ne']
    ring
  have h₂ : (s+t)*((u (2:Fin 3):ℝ)-(u (1:Fin 3):ℝ))=t := by
    change (s+t)*(1-s/(s+t))=t
    field_simp [(add_pos hs ht).ne']
    ring
  have hGrid := integral_hermitianBrownian_grid_tensor_eq_native (add_pos hs ht) x u hu rfl
    (![1,g] : Fin 2 → ((Fin n → ℝ) →ᵇ ℝ))
  have hStep : (List.ofFn (fun i : Fin 2 =>
        ((⟨(s+t)*((u i.succ:ℝ)-(u i.castSucc:ℝ)),
          mul_pos (add_pos hs ht) (sub_pos.mpr (hu (Fin.castSucc_lt_succ (i := i))))⟩ : {r : ℝ // 0 < r}),
            (![1,g] : Fin 2 → ((Fin n → ℝ) →ᵇ ℝ)) i)))=
      [(⟨s,hs⟩,1),(⟨t,ht⟩,g)] := by
    simp only [List.ofFn_succ,List.ofFn_zero]
    congr 1
    · apply Prod.ext
      · exact Subtype.ext h₁
      · rfl
    · congr 1
      apply Prod.ext
      · exact Subtype.ext h₂
      · rfl
  rw [hStep] at hGrid
  have hInt : (∫ p,g (p unitTimeOne) ∂hermitianBrownianEigenMeasure (s+t) x)=
      dysonMotionTransitionTest (add_pos hs ht) g x.val := by
    change _=∫ y,g y ∂dysonMotionMeasure (s+t) (orderedVector x.val)
    rw [orderedVector_eq_of_monotone x.val x.property]
    have hMap := hermitianBrownianEigenMeasure_map_eval (add_pos hs ht) x
      (τ := unitTimeOne) (show 0 < (unitTimeOne:ℝ) by norm_num [unitTimeOne])
    simp only [unitTimeOne,mul_one] at hMap
    rw [←hMap]
    exact (integral_map (continuous_eval_const (x := unitTimeOne)).measurable.aemeasurable
      g.continuous.aestronglyMeasurable).symm
  have hTensor : (∫ p,∏ i : Fin 2,(![1,g] : Fin 2 → ((Fin n → ℝ) →ᵇ ℝ)) i (p (u i.succ))
      ∂hermitianBrownianEigenMeasure (s+t) x)=∫ p,g (p unitTimeOne)
        ∂hermitianBrownianEigenMeasure (s+t) x := by
    simp [Fin.prod_univ_succ,u]
  rw [hTensor,hInt] at hGrid
  simpa [dysonNativeTensorTest] using hGrid.symm

/-- Chapman--Kolmogorov as an equality of genuine probability
mixtures of the native positive-time kernels. -/
theorem dysonMotionLaw_semigroup {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : closedChamber n) :
    continuousProbabilityMixture (fun y => dysonMotionLaw ht (orderedVector y))
      ((continuous_dysonMotionLaw ht).comp continuous_orderedVector) (dysonMotionLaw hs x)=
      dysonMotionLaw (add_pos hs ht) x := by
  letI : IsProbabilityMeasure ((dysonMotionLaw (add_pos hs ht) x : ProbabilityMeasure (Fin n → ℝ)) : Measure (Fin n → ℝ)) :=
    (dysonMotionLaw (add_pos hs ht) x).property
  letI : IsProbabilityMeasure ((continuousProbabilityMixture (fun y => dysonMotionLaw ht (orderedVector y))
      ((continuous_dysonMotionLaw ht).comp continuous_orderedVector) (dysonMotionLaw hs x) :
        ProbabilityMeasure (Fin n → ℝ)) : Measure (Fin n → ℝ)) :=
    (continuousProbabilityMixture (fun y => dysonMotionLaw ht (orderedVector y))
      ((continuous_dysonMotionLaw ht).comp continuous_orderedVector) (dysonMotionLaw hs x)).property
  apply Subtype.ext
  change ((continuousProbabilityMixture (fun y => dysonMotionLaw ht (orderedVector y))
      ((continuous_dysonMotionLaw ht).comp continuous_orderedVector) (dysonMotionLaw hs x) :
        ProbabilityMeasure (Fin n → ℝ)) : Measure (Fin n → ℝ))=dysonMotionMeasure (s+t) x
  letI : IsProbabilityMeasure (dysonMotionMeasure (s+t) x) :=
    (dysonMotionLaw (add_pos hs ht) x).property
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_continuousProbabilityMixture]
  have h := dysonMotionTransitionTest_semigroup hs ht x g
  change (∫ y,dysonMotionTransitionTest ht g y ∂dysonMotionMeasure s (orderedVector x.val))=
    ∫ y,g y ∂dysonMotionMeasure (s+t) (orderedVector x.val) at h
  rw [orderedVector_eq_of_monotone x.val x.property] at h
  exact h

/-- The native heat law has the actual Chapman--Kolmogorov
setwise integral, without a strict-start restriction. -/
theorem dysonMotionMeasure_chapmanKolmogorov {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : closedChamber n) {E : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) :
    dysonMotionMeasure (s+t) x E=
      ∫⁻ y,dysonMotionMeasure t (orderedVector y) E ∂dysonMotionMeasure s x := by
  have h := congrArg (fun R : ProbabilityMeasure (Fin n → ℝ) => (R : Measure (Fin n → ℝ)) E)
    (dysonMotionLaw_semigroup hs ht x)
  change (continuousProbabilityMixture (fun y => dysonMotionLaw ht (orderedVector y))
      ((continuous_dysonMotionLaw ht).comp continuous_orderedVector) (dysonMotionLaw hs x) :
        Measure (Fin n → ℝ)) E=dysonMotionMeasure (s+t) x E at h
  rw [continuousProbabilityMixture_apply _ _ _ hE] at h
  exact h.symm

/-- At zero time the transition is the identity test, equivalently
the Dirac probability kernel. -/
def dysonMotionTransitionTestNonnegative {n : ℕ} (t : ℝ)
    (g : (Fin n → ℝ) →ᵇ ℝ) : (Fin n → ℝ) →ᵇ ℝ :=
  if ht : 0 < t then dysonMotionTransitionTest ht g else g

@[simp] theorem dysonMotionTransitionTestNonnegative_zero {n : ℕ}
    (g : (Fin n → ℝ) →ᵇ ℝ) : dysonMotionTransitionTestNonnegative 0 g=g := by
  simp [dysonMotionTransitionTestNonnegative]

theorem dysonMotionTransitionTestNonnegative_semigroup {n : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : closedChamber n) (g : (Fin n → ℝ) →ᵇ ℝ) :
    dysonMotionTransitionTestNonnegative s (dysonMotionTransitionTestNonnegative t g) x.val=
      dysonMotionTransitionTestNonnegative (s+t) g x.val := by
  by_cases hs' : 0 < s
  · by_cases ht' : 0 < t
    · simp only [dysonMotionTransitionTestNonnegative,dif_pos hs',dif_pos ht',dif_pos (add_pos hs' ht')]
      exact dysonMotionTransitionTest_semigroup hs' ht' x g
    · have h0 : t=0 := by linarith
      subst t
      simp
  · have h0 : s=0 := by linarith
    subst s
    simp

end
end AggarwalHuang
