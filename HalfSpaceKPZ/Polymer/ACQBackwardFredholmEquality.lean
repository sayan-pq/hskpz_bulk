module

public import HalfSpaceKPZ.Polymer.ACQBackwardResidueProjection
public import HalfSpaceKPZ.Polymer.ACQFiniteFredholmFactorization
public import HalfSpaceKPZ.Polymer.ACQInitialMellinContinuity
public import HalfSpaceKPZ.Polymer.ACQBackwardContourSweep

/-! # Determinant cancellation for the backward shift -/

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem integrable_kernelProduct {U K : ℝ → ℝ → ℂ}
    (mU : Continuous (Function.uncurry U)) (mK : Continuous (Function.uncurry K))
    {g : ℝ → ℝ} (ig : Integrable g) (hU : ∀ x y, ‖U x y‖ ≤ g y)
    {h : ℝ → ℝ} (hK : ∀ x y, ‖K x y‖ ≤ h y) (x y : ℝ) :
    Integrable (fun z ↦ U x z*K z y) := by
  have hC : Continuous (fun z ↦ U x z*K z y) :=
    (mU.comp (continuous_const.prodMk continuous_id)).mul
      (mK.comp (continuous_id.prodMk continuous_const))
  have hg (z : ℝ) : 0 ≤ g z := (norm_nonneg (U x z)).trans (hU x z)
  refine (ig.mul_const (h y)).mono' hC.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hU x z) (hK z y) (norm_nonneg _) (hg z)

/-- The exact increment on each unit strip is enough for the initial
determinant identity, using the same integrable envelope on every displaced line. -/
theorem fredholmPlusDet_initial_eq_of_backward_cells (n : ℕ) (hd : 4 ≤ n+1)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r)
    (E : ℕ → ℝ → ℝ → ℂ)
    (hInit : E 0 = initialMellinBranchKernel (n+1) γ r false)
    (hCell : ∀ j x y, E (j+1) x y-E j x y = backwardSineResidueKernel (n+1) (j+1) γ r x y +
      ∫ z, backwardSineResidueKernel (n+1) (j+1) γ r x z * initialHomogeneousSplitKernel n γ r z y)
    (hE : ∃ g : ℝ → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y) ∧ ∀ j,
      Measurable (Function.uncurry (E j)) ∧ ∀ x y, ‖E j x y‖ ≤ g y)
    (hLim : ∀ x y, Tendsto (fun j ↦ E j x y) atTop (𝓝 0)) :
    fredholmPlusDet volume (initialHomogeneousSplitKernel n γ r) =
      fredholmPlusDet volume (homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4)) := by
  let K := initialHomogeneousSplitKernel n γ r
  let R := homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4)
  let U (j : ℕ) := backwardSineResidueSum (n+1) j γ r
  have mK := continuous_initialHomogeneousSplitKernel n hd hγ r
  have mR := continuous_initialHomogeneousRightMellinKernel (n+1) hd hγ r
  have mU (j : ℕ) : Continuous (Function.uncurry (U j)) :=
    continuous_backwardSineResidueSum (n+1) j (by linarith)
  have hU (j : ℕ) := exists_backwardSineResidueSum_envelope (n+1) j (by omega) (r := r) (show 1 ≤ γ by linarith)
  obtain ⟨D,iD,hD,hBounds⟩ := exists_initialHomogeneousSplitRightMellinKernel_envelope n hd hγ r
  have hKB (x y : ℝ) : ‖K x y‖ ≤ D y := (hBounds x y).1
  have hFactor (j : ℕ) : fredholmProductKernel volume (U j) K = fun x y ↦ R x y+E j x y := by
    induction j with
    | zero =>
      funext x y
      change fredholmProductKernel volume (U 0) K x y = homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4) x y + E 0 x y
      rw [initialHomogeneousRightMellinKernel_eq_branch, hInit]
      simpa [fredholmProductKernel,U,backwardSineResidueSum,K] using
        congrFun (congrFun (initialHomogeneousSplitKernel_eq_branches n γ r) x) y
    | succ j ih =>
      let V := backwardSineResidueKernel (n+1) (j+1) γ r
      have mV : Continuous (Function.uncurry V) :=
        continuous_backwardSineResidueKernel _ _ (by linarith) (by omega)
      obtain ⟨G,iG,_,hG⟩ := hU j
      obtain ⟨H,iH,_,hH⟩ := exists_backwardSineResidueKernel_envelope (n+1) (j+1)
        (by omega) (by omega) (r := r) (show 1 ≤ γ by linarith)
      have huv (x y : ℝ) : U (j+1) x y = U j x y+V x y := sum_range_succ _ _
      funext x y
      have hI := congrFun (congrFun ih x) y
      have hC := hCell j x y
      have iU := integrable_kernelProduct (mU j) mK iG hG hKB x y
      have iV := integrable_kernelProduct mV mK iH hH hKB x y
      have hInt : (∫ z, U (j+1) x z*K z y) = (∫ z, U j x z*K z y)+(∫ z, V x z*K z y) := by
        simp only [huv,add_mul]
        exact integral_add iU iV
      change E (j+1) x y-E j x y = V x y+∫ z, V x z*K z y at hC
      unfold fredholmProductKernel at hI ⊢
      rw [huv,hInt]
      linear_combination hI-hC
  obtain ⟨g,ig,hg,hEB⟩ := hE
  symm
  apply fredholmPlusDet_eq_of_factorization_remainder R K U (fun j x y ↦ -E j x y) mK iD hD hKB
  · exact Eventually.of_forall fun j ↦ by simpa only [sub_neg_eq_add] using hFactor j
  · exact Eventually.of_forall fun j ↦ ⟨mU j,hU j⟩
  · exact Eventually.of_forall fun j ↦ fredholmPlusDet_backwardSineResidueSum_eq_one (n+1) j (by omega) hγ hr
  · refine Eventually.of_forall fun j ↦ ?_
    rw [show (fun x y ↦ R x y- -E j x y) = (fun x y ↦ R x y+E j x y) from funext fun x ↦ funext fun y ↦ sub_neg_eq_add _ _]
    change Measurable (Function.uncurry R + Function.uncurry (E j))
    exact mR.measurable.add (hEB j).1
  · exact iD.add ig
  · exact fun y ↦ add_nonneg (hD y) (hg y)
  · exact Eventually.of_forall fun j x y ↦ by
      rw [sub_neg_eq_add]
      exact (norm_add_le _ _).trans (add_le_add (hBounds x y).2 ((hEB j).2 x y))
  · intro x y
    simpa only [neg_zero] using (hLim x y).neg

/-- The exact unit-strip contour computation implies the finite equality
for the pure right and the signed initial Mellin determinants. -/
theorem fredholmPlusDet_initial_eq_of_farLeft_cells (n : ℕ) (hd : 4 ≤ n+1)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r)
    (hCell : ∀ j x y, farLeftMellinKernel (n+1) γ r (j+1) x y-farLeftMellinKernel (n+1) γ r j x y =
      backwardSineResidueKernel (n+1) (j+1) γ r x y +
        ∫ z, backwardSineResidueKernel (n+1) (j+1) γ r x z * initialHomogeneousSplitKernel n γ r z y) :
    fredholmPlusDet volume (initialHomogeneousSplitKernel n γ r) =
      fredholmPlusDet volume (homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4)) :=
  fredholmPlusDet_initial_eq_of_backward_cells n hd hγ hr (farLeftMellinKernel (n+1) γ r)
    (funext fun x ↦ funext fun y ↦ farLeftMellinKernel_zero (n+1) γ r x y) hCell
    (exists_farLeftMellinKernel_envelope (n+1) hd hγ hr) (tendsto_farLeftMellinKernel_zero (n+1) hd hγ hr)

/-- The signed split and pure right Mellin contours give equal Fredholm
determinants at each finite rank in the integrable parameter range. -/
theorem fredholmPlusDet_initial_eq_rightMellin (n : ℕ) (hd : 4 ≤ n+1)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) :
    fredholmPlusDet volume (initialHomogeneousSplitKernel n γ r) =
      fredholmPlusDet volume (homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4)) :=
  fredholmPlusDet_initial_eq_of_farLeft_cells n hd hγ hr (farLeftMellinKernel_succ_sub n · hγ hr)

/-- The mixed Fredholm coefficients vanish in the exact intermediate-disorder scaling. -/
theorem fullOriginSquareFiniteMixedLimit : FullOriginSquareFiniteMixedLimit :=
  fullOriginSquareFiniteMixedLimit_of_finite_mellinEquality fun n _ _ hγ hr hd ↦
    fredholmPlusDet_initial_eq_rightMellin n (by omega) hγ hr

/-- The full-space scalar Airy crossover law for the actual SHE kernel. -/
theorem fullSHEAiryCrossoverLaw (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    FullSHEAiryCrossoverLaw F :=
  fullSHEAiryCrossoverLaw_of_squareFiniteMixedLimit F fullOriginSquareFiniteMixedLimit

end HalfSpaceKPZ.Polymer
