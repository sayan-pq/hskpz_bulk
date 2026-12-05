module

public import HalfSpaceKPZ.Polymer.FredholmProductSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Group.Matrix

/-! # Continuity of Fredholm series with a common finite degree -/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- On a finite measure space, a uniform kernel bound supplies an
integrable majorant for every individual Fredholm coefficient. -/
theorem tendsto_fredholmPlusTerm_of_bounded_kernels {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [IsFiniteMeasure μ] {K : ℕ → X → X → 𝕜} {L : X → X → 𝕜}
    (mK : ∀ i, Measurable (Function.uncurry (K i))) {C : ℝ}
    (hB : ∀ᶠ i in atTop, ∀ x y, ‖K i x y‖ ≤ C)
    (hT : ∀ x y, Tendsto (fun i ↦ K i x y) atTop (𝓝 (L x y))) (n : ℕ) :
    Tendsto (fun i ↦ fredholmPlusTerm μ (K i) n) atTop (𝓝 (fredholmPlusTerm μ L n)) := by
  let F (J : X → X → 𝕜) (x : Fin n → X) := (Matrix.of fun a b ↦ J (x a) (x b)).det
  let ρ : Measure (Fin n → X) := Measure.pi fun _ ↦ μ
  have hM (i : ℕ) : Measurable (F (K i)) := by
    have h (a b : Fin n) : Measurable (fun x : Fin n → X ↦ K i (x a) (x b)) := by
      change Measurable (Function.uncurry (K i) ∘ fun x : Fin n → X ↦ (x a,x b))
      exact (mK i).comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
    unfold F
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact measurable_sum _ fun σ _ ↦ (measurable_prod _ fun a _ ↦ h (σ a) a).const_mul _
  have hQ (x : Fin n → X) : Tendsto (fun i ↦ F (K i) x) atTop (𝓝 (F L x)) := by
    unfold F
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact tendsto_finsetSum _ fun σ _ ↦ (tendsto_finsetProd _ fun a _ ↦ hT (x (σ a)) (x a)).const_mul _
  have hI : Tendsto (fun i ↦ ∫ x, F (K i) x ∂ρ) atTop (𝓝 (∫ x, F L x ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (n.factorial:ℝ)*C^n)
      (Eventually.of_forall fun i ↦ (hM i).aestronglyMeasurable) ?_ (integrable_const _) (ae_of_all _ hQ)
    filter_upwards [hB] with i hi
    apply ae_of_all
    intro x
    unfold F
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      norm_det_le_factorial_mul_prod (Matrix.of fun a b ↦ K i (x a) (x b)) (fun _ ↦ C)
        (fun a b ↦ hi (x a) (x b))
  exact hI.const_mul _

/-- Uniformly bounded kernels with a common finite degree converge in
Fredholm determinant when all entries converge. The limit automatically
has the same finite degree. -/
theorem tendsto_fredholmPlusDet_of_bounded_kernels_of_finite_terms {X 𝕜 : Type*}
    [MeasurableSpace X] [RCLike 𝕜] (μ : Measure X) [IsFiniteMeasure μ]
    {K : ℕ → X → X → 𝕜} {L : X → X → 𝕜}
    (mK : ∀ i, Measurable (Function.uncurry (K i))) {C : ℝ}
    (hB : ∀ᶠ i in atTop, ∀ x y, ‖K i x y‖ ≤ C)
    (hT : ∀ x y, Tendsto (fun i ↦ K i x y) atTop (𝓝 (L x y)))
    {d : ℕ} (hfin : ∀ᶠ i in atTop, ∀ k : ℕ, d < k → fredholmPlusTerm μ (K i) k = 0) :
    Tendsto (fun i ↦ fredholmPlusDet μ (K i)) atTop (𝓝 (fredholmPlusDet μ L)) := by
  have hTerm := tendsto_fredholmPlusTerm_of_bounded_kernels μ mK hB hT
  have hL (k : ℕ) (hk : d < k) : fredholmPlusTerm μ L k = 0 :=
    tendsto_nhds_unique (hTerm k) (tendsto_const_nhds.congr' (hfin.mono fun i hi ↦ (hi k hk).symm))
  have he (J : X → X → 𝕜) (hJ : ∀ k : ℕ, d < k → fredholmPlusTerm μ J k = 0) :
      fredholmPlusDet μ J = ∑ k ∈ range (d+1), fredholmPlusTerm μ J k := by
    unfold fredholmPlusDet
    exact tsum_eq_sum fun k hk ↦ hJ k (by simpa only [mem_range,not_lt,Nat.succ_le_iff] using hk)
  rw [he L hL]
  exact (tendsto_finsetSum (range (d+1)) (fun k _ ↦ hTerm k)).congr'
    (hfin.mono fun i hi ↦ (he (K i) hi).symm)

end HalfSpaceKPZ.Polymer
