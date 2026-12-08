import SixVertexJams.HermitianRadialDerivatives
import SixVertexJams.WeylChamberIntegral

/-!
# The radial second derivative of a Hermitian spectral function
-/

namespace SixVertexJams.Dyson

open Set Filter Matrix Polynomial
open scoped BigOperators Topology

noncomputable section

def finiteIncreasingEigenvalues {n : ℕ} (A : HermitianMatrix (Fin n)) (i : Fin n) : ℝ :=
  increasingEigenvalues A ((finCongr (Fintype.card_fin n)).symm i)

theorem finiteIncreasingEigenvalues_eq_of_prod_eq {n : ℕ}
    (A : HermitianMatrix (Fin n)) (v : Fin n → ℝ) (hv : Monotone v)
    (hP : (∏ i, (X - C (v i : ℂ))) = A.val.charpoly) :
    v = finiteIncreasingEigenvalues A := by
  let e := finCongr (Fintype.card_fin n)
  let w := v ∘ e
  have hw : Monotone w := fun _ _ h => hv h
  have hW : (∏ i, (X - C (w i : ℂ))) = A.val.charpoly := by
    rw [← hP]
    exact Fintype.prod_equiv e _ _ fun i => rfl
  have h := increasingVector_eq_of_prod_eq A w hw hW
  funext i
  simpa only [w, Function.comp_apply, Equiv.apply_symm_apply, finiteIncreasingEigenvalues, e]
    using congrFun h (e.symm i)

def rootPairStep {n : ℕ} (i j : Fin n) : Fin n → ℝ :=
  Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) - Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)

def hermitianCoordinateValue (imaginary : Bool) (h : ℝ) : ℂ :=
  ((h : ℂ) * (if imaginary then Complex.I else 1)) / (Real.sqrt 2 : ℝ)

def hermitianCoordinateSpectralCurve {n : ℕ} {κ : Type*} [DecidableEq κ]
    (e : Fin 2 ⊕ κ ≃ Fin n) (x : Fin n → ℝ) (imaginary : Bool) (h : ℝ) : Fin n → ℝ :=
  finiteIncreasingEigenvalues
    ⟨hermitianCoordinatePerturbation e x (hermitianCoordinateValue imaginary h),
      isHermitian_hermitianCoordinatePerturbation _ _ _⟩

private theorem lowerTwoBlockRoot_coordinate (a b h : ℝ) (imaginary : Bool) :
    lowerTwoBlockRoot a b (hermitianCoordinateValue imaginary h) =
      (a + b) / 2 - normalizedTwoBlockRadius (b - a) h := by
  cases imaginary
  · simpa only [hermitianCoordinateValue, Bool.false_eq_true, if_false, mul_one] using
      lowerTwoBlockRoot_realCoordinate a b h
  · exact lowerTwoBlockRoot_imaginaryCoordinate a b h

private theorem upperTwoBlockRoot_coordinate (a b h : ℝ) (imaginary : Bool) :
    upperTwoBlockRoot a b (hermitianCoordinateValue imaginary h) =
      (a + b) / 2 + normalizedTwoBlockRadius (b - a) h := by
  cases imaginary
  · simpa only [hermitianCoordinateValue, Bool.false_eq_true, if_false, mul_one] using
      upperTwoBlockRoot_realCoordinate a b h
  · exact upperTwoBlockRoot_imaginaryCoordinate a b h

/-- Near a diagonal with distinct entries, the actual ordered eigenvalue
vector is the curve given by the two moving roots. -/
theorem eventually_hermitianCoordinateSpectralCurve_eq {n : ℕ} {κ : Type*}
    [DecidableEq κ] [Fintype κ]
    (e : Fin 2 ⊕ κ ≃ Fin n) (x : Fin n → ℝ) (hx : StrictMono x)
    (he : e (.inl 0) < e (.inl 1)) (imaginary : Bool) :
    let i := e (.inl 0)
    let j := e (.inl 1)
    hermitianCoordinateSpectralCurve e x imaginary =ᶠ[𝓝 (0 : ℝ)]
      offDiagonalRootCurve x (rootPairStep i j) (x j - x i) := by
  dsimp only
  let i := e (Sum.inl 0)
  let j := e (Sum.inl 1)
  let d := x j - x i
  let v := offDiagonalRootCurve x (rootPairStep i j) d
  have hij : i ≠ j := he.ne
  have hd : 0 < d := sub_pos.mpr (hx he)
  have hv0 : v 0 = x := offDiagonalRootCurve_zero _ _ hd
  have hvC : ContinuousAt v 0 := (hasDerivAt_offDiagonalRootCurve x (rootPairStep i j) hd 0).continuousAt
  have ho : ∀ᶠ h in 𝓝 (0 : ℝ), v h ∈ strictChamber n := by
    apply hvC.eventually
    rw [hv0]
    exact (isOpen_strictChamber n).mem_nhds hx
  filter_upwards [ho] with h hh
  symm
  apply finiteIncreasingEigenvalues_eq_of_prod_eq _ _ (show StrictMono (v h) from hh).monotone
  have hI : v h i = lowerTwoBlockRoot (x i) (x j) (hermitianCoordinateValue imaginary h) := by
    rw [lowerTwoBlockRoot_coordinate]
    change x i + (normalizedTwoBlockRadius d h - d / 2) *
      (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) i - Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ) i) = _
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_same]
    dsimp [d]
    ring
  have hJ : v h j = upperTwoBlockRoot (x i) (x j) (hermitianCoordinateValue imaginary h) := by
    rw [upperTwoBlockRoot_coordinate]
    change x j + (normalizedTwoBlockRadius d h - d / 2) *
      (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) j - Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ) j) = _
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
    dsimp [d]
    ring
  have hOther (k : κ) : v h (e (.inr k)) = x (e (.inr k)) := by
    have hi : e (.inr k) ≠ i := fun eq => by
      have := e.injective eq
      cases this
    have hj : e (.inr k) ≠ j := fun eq => by
      have := e.injective eq
      cases this
    change x (e (.inr k)) + (normalizedTwoBlockRadius d h - d / 2) *
      (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) (e (.inr k)) - Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ) (e (.inr k))) = _
    rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, sub_self, mul_zero, add_zero]
  have hProd : (∏ k : Fin n, (X - C (v h k : ℂ))) =
      ∏ k : Fin 2 ⊕ κ, (X - C (v h (e k) : ℂ)) :=
    (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  change (∏ k : Fin n, (X - C (v h k : ℂ))) =
    (hermitianCoordinatePerturbation e x (hermitianCoordinateValue imaginary h)).charpoly
  rw [hProd, Fintype.prod_sum_type, Fin.prod_univ_two,
    charpoly_hermitianCoordinatePerturbation]
  change (X - C (v h i : ℂ)) * (X - C (v h j : ℂ)) * (∏ k : κ, (X - C (v h (e (.inr k)) : ℂ))) = _
  simp only [hI, hJ, hOther]
  rfl

/-- The exact radial correction of one normalized off-diagonal coordinate
of a smooth function of the ordered eigenvalues at a strict diagonal. -/
theorem hasDerivAt_deriv_comp_hermitianCoordinateSpectralCurve_zero {n : ℕ} {κ : Type*}
    [DecidableEq κ] [Fintype κ]
    (e : Fin 2 ⊕ κ ≃ Fin n) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Fin n → ℝ) (hx : StrictMono x) (he : e (.inl 0) < e (.inl 1))
    (imaginary : Bool) :
    let i := e (.inl 0)
    let j := e (.inl 1)
    HasDerivAt (deriv (f ∘ hermitianCoordinateSpectralCurve e x imaginary))
      (fderiv ℝ f x ((x j - x i)⁻¹ • rootPairStep i j)) 0 := by
  dsimp only
  have hEq : f ∘ hermitianCoordinateSpectralCurve e x imaginary =ᶠ[𝓝 (0 : ℝ)]
      f ∘ offDiagonalRootCurve x (rootPairStep (e (.inl 0)) (e (.inl 1))) (x (e (.inl 1)) - x (e (.inl 0))) :=
    (eventually_hermitianCoordinateSpectralCurve_eq e x hx he imaginary).mono fun _ h => congrArg f h
  exact (hasDerivAt_deriv_comp_offDiagonalRootCurve_zero f hf x _
    (sub_pos.mpr (hx he))).congr_of_eventuallyEq hEq.deriv

end

end SixVertexJams.Dyson
