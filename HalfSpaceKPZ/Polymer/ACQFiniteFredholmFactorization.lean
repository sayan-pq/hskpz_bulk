module

public import HalfSpaceKPZ.Polymer.FredholmComplexMultiplicativity
public import HalfSpaceKPZ.Polymer.ACQLeftFiniteResidual

/-! # Fredholm cancellation from finite contour factorizations -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Exact finite factorizations with determinant-one multipliers give
the limiting determinant identity, provided the remainder tends to
zero under a common column envelope. No limit of the multipliers is needed. -/
theorem fredholmPlusDet_eq_of_factorization_remainder
    (R K : ℝ → ℝ → ℂ) (U E : ℕ → ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K))
    {gK : ℝ → ℝ} (iK : Integrable gK) (gK₀ : ∀ y, 0 ≤ gK y)
    (hKB : ∀ x y, ‖K x y‖ ≤ gK y)
    (hFactor : ∀ᶠ j in atTop,
      fredholmProductKernel volume (U j) K = fun x y ↦ R x y-E j x y)
    (hU : ∀ᶠ j in atTop, Continuous (Function.uncurry (U j)) ∧
      ∃ g : ℝ → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y) ∧ ∀ x y, ‖U j x y‖ ≤ g y)
    (hUnit : ∀ᶠ j in atTop, fredholmPlusDet volume (U j) = 1)
    (mR : ∀ᶠ j in atTop, Measurable (Function.uncurry (fun x y ↦ R x y-E j x y)))
    {g : ℝ → ℝ} (ig : Integrable g) (g₀ : ∀ y, 0 ≤ g y)
    (hR : ∀ᶠ j in atTop, ∀ x y, ‖R x y-E j x y‖ ≤ g y)
    (hE : ∀ x y, Tendsto (fun j ↦ E j x y) atTop (𝓝 0)) :
    fredholmPlusDet volume R = fredholmPlusDet volume K := by
  let W (j : ℕ) (x y : ℝ) := R x y-E j x y
  have hConstant : ∀ᶠ j in atTop, fredholmPlusDet volume (W j) = fredholmPlusDet volume K := by
    filter_upwards [hFactor,hU,hUnit] with j hf hu hunit
    obtain ⟨mU,gU,iU,gU₀,hUB⟩ := hu
    change fredholmPlusDet volume (fun x y ↦ R x y-E j x y) = _
    rw [← hf,fredholmPlusDet_mul_of_columnEnvelopes (U j) K mU hK iU iK gU₀ gK₀ hUB hKB,hunit,one_mul]
  have hLim := tendsto_fredholmPlusDet_of_columnEnvelope volume W R mR ig g₀
    (S := univ) (ae_of_all _ fun _ ↦ mem_univ _)
    (hR.mono fun j hj x _ y _ ↦ hj x y) (fun x _ y _ ↦ by
      simpa only [W,sub_zero] using tendsto_const_nhds.sub (hE x y))
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hConstant.mono fun _ hj ↦ hj.symm))

/-- The exact finite determinant equality suffices for the scalar
crossover, by the uniform control of the discarded positive tail. -/
theorem fullOriginSquareFiniteMixedLimit_of_finite_mellinEquality
    (h : ∀ (n : ℕ) {γ r : ℝ}, 3/2 ≤ γ → 0 < r → 8 ≤ n+1 →
      fredholmPlusDet volume (initialHomogeneousSplitKernel n γ r) =
        fredholmPlusDet volume (homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4))) :
    FullOriginSquareFiniteMixedLimit := by
  apply fullOriginSquareLeftMixedLimit_iff_finite.mp
  intro t ht s κ _
  have hScale : Tendsto (fun N : ℕ ↦ t*(N:ℝ)/2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht).atTop_div_const two_pos
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hScale.eventually_ge_atTop (7:ℝ),eventually_gt_atTop (0:ℕ)] with N hN hPos
  let n := ⌊t*(N:ℝ)/2⌋.toNat
  let c := latticeTheta N
  let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
  have hγ : 3/2 ≤ 2*c := by
    have hOne : 1 ≤ (N:ℝ) := by exact_mod_cast hPos
    have hSq := Real.one_le_sqrt.mpr hOne
    unfold c latticeTheta
    linarith
  have hr : 0 < r := by unfold r; positivity
  have hn : 8 ≤ n+1 := by
    have hN' : (7:ℤ) ≤ ⌊t*(N:ℝ)/2⌋ := Int.le_floor.mpr (by simpa using hN)
    have : 7 ≤ n := Int.toNat_le_toNat hN'
    omega
  change 0 = fredholmPlusDet volume (initialHomogeneousSplitKernel n (2*c) r) -
    fredholmPlusDet volume (homogeneousRightMellinKernel (n+1) (2*c) r (1/4) (1/4))
  rw [h n hγ hr hn,sub_self]

end HalfSpaceKPZ.Polymer
