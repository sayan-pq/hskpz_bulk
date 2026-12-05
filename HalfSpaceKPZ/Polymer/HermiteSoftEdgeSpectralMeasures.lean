module

public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeSpectralExpansion
public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeLaplaceContinuity

/-! # Positive tilted upper-edge spectral measures and their Mehler transforms -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The shifted spectral coordinate of a Hermite mode. Occupied modes are
exactly the modes with positive coordinate. -/
@[expose] def hermiteSoftEdgeSpectralCoordinate (n i : ℕ) : ℝ :=
  hermiteSoftEdgeTimeMesh (n+1)*(((n+1:ℕ):ℝ)-(i:ℝ))

theorem hermiteSoftEdgeSpectralCoordinate_pos_iff (n i : ℕ) :
    0 < hermiteSoftEdgeSpectralCoordinate n i ↔ i < n+1 := by
  have h : 0 < hermiteSoftEdgeTimeMesh (n+1) := by unfold hermiteSoftEdgeTimeMesh; positivity
  rw [hermiteSoftEdgeSpectralCoordinate,mul_pos_iff_of_pos_left h,sub_pos,Nat.cast_lt]

/-- The Mehler kernel at fixed scaled time and spatial coordinates. -/
@[expose] def shiftedMehlerSpectralKernel (n : ℕ) (d x y : ℝ) : ℝ :=
  let h := hermiteSoftEdgeTimeMesh (n+1)*d
  hermiteSoftEdgeSpatialMesh (n+1)*exp (((n+1:ℕ):ℝ)*h)*symmetricMehlerKernel h
    (hermiteSoftEdgePosition (n+1) x) (hermiteSoftEdgePosition (n+1) y)

/-- The two-point Hermite combination is squared to give a positive spectral
measure, including in the off-diagonal spatial case. -/
@[expose] def hermiteSoftEdgeSpectralSquare (n i : ℕ) (x y c : ℝ) : ℝ :=
  (gaussianHermiteFunction i (hermiteSoftEdgePosition (n+1) x)+
    c*gaussianHermiteFunction i (hermiteSoftEdgePosition (n+1) y))^2

private theorem hasSum_hermiteSoftEdgeSpectralSquare (n : ℕ) {a : ℝ} (ha : 0 < a) (x y c : ℝ) :
    HasSum (fun i : ℕ => hermiteSoftEdgeSpatialMesh (n+1)*exp (a*hermiteSoftEdgeSpectralCoordinate n i)*
      hermiteSoftEdgeSpectralSquare n i x y c)
      (shiftedMehlerSpectralKernel n a x x+2*c*shiftedMehlerSpectralKernel n a x y+
        c^2*shiftedMehlerSpectralKernel n a y y) := by
  let N := n+1
  let X := hermiteSoftEdgePosition N x
  let Y := hermiteSoftEdgePosition N y
  let h := hermiteSoftEdgeTimeMesh N*a
  let B := hermiteSoftEdgeSpatialMesh N*exp ((N:ℝ)*h)
  have hh : 0 < h := mul_pos (by unfold hermiteSoftEdgeTimeMesh N; positivity) ha
  have hxx := hasSum_exp_mul_gaussianHermiteFunction_pair hh X X
  have hxy := hasSum_exp_mul_gaussianHermiteFunction_pair hh X Y
  have hyy := hasSum_exp_mul_gaussianHermiteFunction_pair hh Y Y
  have H := ((hxx.add (hxy.mul_left (2*c))).add (hyy.mul_left (c^2))).mul_left B
  convert H using 1
  · funext i
    have he : a*hermiteSoftEdgeSpectralCoordinate n i = (N:ℝ)*h+(-(i:ℝ)*h) := by
      unfold hermiteSoftEdgeSpectralCoordinate h N
      ring
    unfold hermiteSoftEdgeSpectralSquare B X Y N
    rw [he,exp_add]
    ring
  · unfold shiftedMehlerSpectralKernel B h X Y N
    ring

/-- Positive Hermite spectral measure tilted by `exp (a*r)`. -/
@[expose] def hermiteTiltedSpectralMeasure (n : ℕ) (a x y c : ℝ) : Measure ℝ :=
  Measure.sum (fun i : ℕ => ENNReal.ofReal (hermiteSoftEdgeSpatialMesh (n+1)*
      exp (a*hermiteSoftEdgeSpectralCoordinate n i)*hermiteSoftEdgeSpectralSquare n i x y c) •
    Measure.dirac (hermiteSoftEdgeSpectralCoordinate n i))

private theorem nonneg_hermiteSpectralMass (n i : ℕ) (a x y c : ℝ) :
    0 ≤ hermiteSoftEdgeSpatialMesh (n+1)*exp (a*hermiteSoftEdgeSpectralCoordinate n i)*
      hermiteSoftEdgeSpectralSquare n i x y c := by
  unfold hermiteSoftEdgeSpatialMesh hermiteSoftEdgeSpectralSquare
  positivity

/-- The exact bilateral Laplace transform of the Hermite tilted spectral
measure is a linear combination of the scaled Mehler kernels. -/
theorem lintegral_exp_hermiteTiltedSpectralMeasure (n : ℕ) (a x y c s : ℝ) (hs : 0 < a+s) :
    (∫⁻ r, ENNReal.ofReal (exp (s*r)) ∂hermiteTiltedSpectralMeasure n a x y c) =
      ENNReal.ofReal (shiftedMehlerSpectralKernel n (a+s) x x+2*c*shiftedMehlerSpectralKernel n (a+s) x y+
        c^2*shiftedMehlerSpectralKernel n (a+s) y y) := by
  let w (i : ℕ) := hermiteSoftEdgeSpatialMesh (n+1)*exp ((a+s)*hermiteSoftEdgeSpectralCoordinate n i)*
      hermiteSoftEdgeSpectralSquare n i x y c
  have hw : Summable w := (hasSum_hermiteSoftEdgeSpectralSquare n hs x y c).summable
  have hh : Measurable (fun r : ℝ => ENNReal.ofReal (exp (s*r))) := by fun_prop
  unfold hermiteTiltedSpectralMeasure
  rw [lintegral_sum_measure,←(hasSum_hermiteSoftEdgeSpectralSquare n hs x y c).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => nonneg_hermiteSpectralMass n i (a+s) x y c) hw]
  apply tsum_congr
  intro i
  rw [lintegral_smul_measure,lintegral_dirac' _ hh,smul_eq_mul,←ENNReal.ofReal_mul (nonneg_hermiteSpectralMass n i a x y c)]
  congr 1
  rw [add_mul,exp_add]
  ring

theorem integrable_exp_hermiteTiltedSpectralMeasure (n : ℕ) (a x y c s : ℝ) (hs : 0 < a+s) :
    Integrable (fun r : ℝ => exp (s*r)) (hermiteTiltedSpectralMeasure n a x y c) := by
  have hm : Continuous (fun r : ℝ => exp (s*r)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (exp_nonneg _)]
  rw [lintegral_exp_hermiteTiltedSpectralMeasure n a x y c s hs]
  exact ENNReal.ofReal_lt_top

theorem isFiniteMeasure_hermiteTiltedSpectralMeasure (n : ℕ) {a : ℝ} (ha : 0 < a) (x y c : ℝ) :
    IsFiniteMeasure (hermiteTiltedSpectralMeasure n a x y c) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ)≠0)).1
  simpa only [zero_mul,exp_zero] using integrable_exp_hermiteTiltedSpectralMeasure n a x y c 0 (by simpa using ha)

/-- The Hermite positive spectral measure as a finite measure. -/
@[expose] def hermiteTiltedSpectralFiniteMeasure (n : ℕ) (a : ℝ) (ha : 0 < a) (x y c : ℝ) : FiniteMeasure ℝ :=
  ⟨hermiteTiltedSpectralMeasure n a x y c,isFiniteMeasure_hermiteTiltedSpectralMeasure n ha x y c⟩

theorem mgf_hermiteTiltedSpectralMeasure (n : ℕ) (a x y c s : ℝ) (hs : 0 < a+s) :
    mgf id (hermiteTiltedSpectralMeasure n a x y c) s =
      shiftedMehlerSpectralKernel n (a+s) x x+2*c*shiftedMehlerSpectralKernel n (a+s) x y+
        c^2*shiftedMehlerSpectralKernel n (a+s) y y := by
  have he := lintegral_exp_hermiteTiltedSpectralMeasure n a x y c s hs
  rw [←ofReal_integral_eq_lintegral_ofReal (integrable_exp_hermiteTiltedSpectralMeasure n a x y c s hs)
    (Eventually.of_forall fun _ => exp_nonneg _)] at he
  have h₀ : 0 ≤ (∫ r : ℝ, exp (s*r) ∂hermiteTiltedSpectralMeasure n a x y c) := integral_nonneg fun _ => exp_nonneg _
  have h₁ : 0 ≤ shiftedMehlerSpectralKernel n (a+s) x x+2*c*shiftedMehlerSpectralKernel n (a+s) x y+
        c^2*shiftedMehlerSpectralKernel n (a+s) y y := by
    rw [←(hasSum_hermiteSoftEdgeSpectralSquare n hs x y c).tsum_eq]
    exact tsum_nonneg (fun i => nonneg_hermiteSpectralMass n i (a+s) x y c)
  simpa only [mgf, id_eq, ENNReal.toReal_ofReal h₀,ENNReal.toReal_ofReal h₁] using congrArg ENNReal.toReal he

end HalfSpaceKPZ.Polymer
