import AggarwalHuang.TallRectangleFirstHolder
import AggarwalHuang.TallRectangleEmpirical

/-!
# Density regularity in Chapter 14

The density witness has finite mass equal to the number of paths
divided by the base rank. The classical locations use mid-rank
quantiles and extended bounds at ranks outside the block.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- Definition 4.21, with the literal extended-real endpoint conventions. -/
def finiteClassicalLocation (μ : Measure ℝ) (n : ℕ) (j : ℤ) : EReal :=
  if j < 1 then ⊤ else if (n:ℤ) < j then ⊥ else
    (upperTailQuantile (fun s => μ.real (Ici s))
      (μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ))) : EReal)

/-- The density approximation at a single time and rank in Definition 14.3. -/
def tallDensityAt (k N n : ℕ) (L t β R : ℝ) : Set Ensemble :=
  {X | ∃ (μ : Measure ℝ) (ρ : ℝ → ℝ),
    Integrable ρ ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
    μ univ = ENNReal.ofReal ((n:ℝ)/(k:ℝ)) ∧
    (∀ x, 0 ≤ ρ x ∧ ρ x ≤ R*Real.sqrt ((n:ℝ)/(k:ℝ))) ∧
    (∀ x ∉ Icc (-R*L) (R*L^(3/4:ℝ)), ρ x = 0) ∧
    ∀ j < n,
      let m := ⌈R*Real.log (N:ℝ)*max (Real.sqrt ((j:ℝ)+1)) (Real.sqrt (k:ℝ))⌉₊
      let e : EReal := (R*((n:ℝ)/(k:ℝ))^(2*β/3:ℝ) : ℝ)
      let x : EReal := (X j (t*onScaleTime k)/onScaleTime k^2 : ℝ)
      finiteClassicalLocation μ n ((j:ℤ)+1+(m:ℤ)) - e ≤ x ∧
        x ≤ finiteClassicalLocation μ n ((j:ℤ)+1-(m:ℤ)) + e}

def tallDensityEvent (k N n : ℕ) (L A β R S : ℝ) : Set Ensemble :=
  {X | ∀ i ≤ n, L^(3*S*tallRectangleChi/2:ℝ)*(k:ℝ) ≤ (i:ℝ) →
    ∀ t ∈ Icc (-A) A, X ∈ tallDensityAt k N i L t β R}

theorem tallDensityEvent_mono_rank {k N n n' : ℕ} {L A β R S : ℝ} (h : n ≤ n') :
    tallDensityEvent k N n' L A β R S ⊆ tallDensityEvent k N n L A β R S :=
  fun _ hX i hi => hX i (hi.trans h)

theorem tallDensityEvent_mono_time {k N n : ℕ} {L A A' β R S : ℝ} (h : A ≤ A') :
    tallDensityEvent k N n L A' β R S ⊆ tallDensityEvent k N n L A β R S :=
  fun _ hX i hi hj t ht => hX i hi hj t ⟨(neg_le_neg h).trans ht.1,ht.2.trans h⟩

end
end AggarwalHuang
