import AggarwalHuang.VerticalGraphPole
import Mathlib.Topology.Piecewise

/-!
# Reflecting an upper height graph across the real axis

The real endpoint is joined continuously; on negative heights the
velocity is the reflected velocity with the orientation reversed.
-/
namespace AggarwalHuang
open Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

def reflectedUpperHeightPath (P : ℝ → ℂ) (y : ℝ) : ℂ :=
  if 0 ≤ y then P y else conj (P (-y))

def reflectedUpperHeightVelocity (V : ℝ → ℂ) (y : ℝ) : ℂ :=
  if 0 ≤ y then V y else -conj (V (-y))

@[simp] theorem reflectedUpperHeightPath_nonneg (P : ℝ → ℂ) {y : ℝ} (hy : 0 ≤ y) :
    reflectedUpperHeightPath P y=P y := by simp only [reflectedUpperHeightPath,if_pos hy]

@[simp] theorem reflectedUpperHeightPath_neg (P : ℝ → ℂ) {y : ℝ} (hy : y < 0) :
    reflectedUpperHeightPath P y=conj (P (-y)) := by
  simp only [reflectedUpperHeightPath,if_neg (not_le.mpr hy)]

@[simp] theorem reflectedUpperHeightVelocity_nonneg (V : ℝ → ℂ) {y : ℝ} (hy : 0 ≤ y) :
    reflectedUpperHeightVelocity V y=V y := by simp only [reflectedUpperHeightVelocity,if_pos hy]

@[simp] theorem reflectedUpperHeightVelocity_neg (V : ℝ → ℂ) {y : ℝ} (hy : y < 0) :
    reflectedUpperHeightVelocity V y= -conj (V (-y)) := by
  simp only [reflectedUpperHeightVelocity,if_neg (not_le.mpr hy)]

theorem continuous_reflectedUpperHeightPath (P : ℝ → ℂ)
    (hP : ContinuousOn P (Ici (0:ℝ))) (hReal : (P 0).im=0) :
    Continuous (reflectedUpperHeightPath P) := by
  change Continuous ((Ici (0:ℝ)).piecewise P (fun y => conj (P (-y))))
  apply continuous_piecewise
  · intro y hy
    have hy0 : y=0 := frontier_Ici_subset (0:ℝ) hy
    subst y
    simpa only [neg_zero] using (Complex.conj_eq_iff_im.mpr hReal).symm
  · simpa only [closure_Ici] using hP
  · have hNeg : MapsTo (fun y : ℝ => -y) (Iic (0:ℝ)) (Ici (0:ℝ)) := fun y hy => show 0 ≤ -y from neg_nonneg.mpr hy
    have h := Complex.continuous_conj.comp_continuousOn (hP.comp continuous_neg.continuousOn hNeg)
    simpa only [compl_Ici, closure_Iio, Function.comp_def] using h

theorem reflectedUpperHeightPath_im (P : ℝ → ℂ)
    (hIm : ∀ y,0 ≤ y → (P y).im=y) (y : ℝ) :
    (reflectedUpperHeightPath P y).im=y := by
  by_cases hy : 0 ≤ y
  · rw [reflectedUpperHeightPath_nonneg P hy,hIm y hy]
  · rw [reflectedUpperHeightPath_neg P (lt_of_not_ge hy),Complex.conj_im,
      hIm (-y) (neg_nonneg.mpr (le_of_not_ge hy)),neg_neg]

theorem hasDerivWithinAt_reflectedUpperHeightPath (P V : ℝ → ℂ)
    (hDeriv : ∀ y,0 < y → HasDerivAt P (V y) y)
    (hZero : HasDerivWithinAt P (V 0) (Ioi (0:ℝ)) 0) (y : ℝ) :
    HasDerivWithinAt (reflectedUpperHeightPath P)
      (reflectedUpperHeightVelocity V y) (Ioi y) y := by
  by_cases hy : 0 ≤ y
  · rw [reflectedUpperHeightVelocity_nonneg V hy]
    have hD : HasDerivWithinAt P (V y) (Ioi y) y := by
      rcases hy.eq_or_lt with h | h
      · simpa only [←h] using hZero
      · exact (hDeriv y h).hasDerivWithinAt
    apply hD.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact reflectedUpperHeightPath_nonneg P (hy.trans (show y < z from hz).le)
    · exact reflectedUpperHeightPath_nonneg P hy
  · have hy0 : y < 0 := lt_of_not_ge hy
    rw [reflectedUpperHeightVelocity_neg V hy0]
    have hD := (hDeriv (-y) (neg_pos.mpr hy0)).scomp y (hasDerivAt_neg y)
    have hConj := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y hD
    have hD' : HasDerivAt (fun z => conj (P (-z))) (-conj (V (-y))) y := by
      have hV : ((-1 : ℝ) • V (-y)) = -V (-y) := neg_one_smul ℝ (V (-y))
      rw [hV] at hConj
      exact hConj
    apply hD'.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hy0)] with z hz
      exact reflectedUpperHeightPath_neg P hz
    · exact reflectedUpperHeightPath_neg P hy0

theorem intervalIntegrable_reflectedUpperHeightVelocity (V : ℝ → ℂ)
    (hV : ∀ a b,IntervalIntegrable V volume a b) (a b : ℝ) :
    IntervalIntegrable (reflectedUpperHeightVelocity V) volume a b := by
  have hNeg : IntervalIntegrable (fun y => V (-y)) volume a b := by
    simpa only [neg_neg] using ((IntervalIntegrable.iff_comp_neg (f := V) (a := -a) (b := -b)).mp (hV (-a) (-b)))
  have hPos := hV a b
  rw [intervalIntegrable_iff] at hNeg hPos ⊢
  have hConj : Integrable (fun y => conj (V (-y))) (volume.restrict (uIoc a b)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hNeg
  change Integrable ((Ici (0:ℝ)).piecewise V (fun y => -conj (V (-y))))
    (volume.restrict (uIoc a b))
  apply Integrable.piecewise (s := Ici (0:ℝ)) measurableSet_Ici.nullMeasurableSet
  · exact Integrable.integrableOn (show Integrable V (volume.restrict (uIoc a b)) from hPos)
  · exact hConj.neg.integrableOn

def reflectedUpperVerticalGraph (P V : ℝ → ℂ)
    (hP : ContinuousOn P (Ici (0:ℝ))) (hReal : (P 0).im=0)
    (hIm : ∀ y,0 ≤ y → (P y).im=y)
    (hDeriv : ∀ y,0 < y → HasDerivAt P (V y) y)
    (hZero : HasDerivWithinAt P (V 0) (Ioi (0:ℝ)) 0)
    (hV : ∀ a b,IntervalIntegrable V volume a b) : VerticalGraph where
  path := reflectedUpperHeightPath P
  velocity := reflectedUpperHeightVelocity V
  continuous_path := continuous_reflectedUpperHeightPath P hP hReal
  im_path := reflectedUpperHeightPath_im P hIm
  hasDerivWithinAt_path := hasDerivWithinAt_reflectedUpperHeightPath P V hDeriv hZero
  intervalIntegrable_velocity := intervalIntegrable_reflectedUpperHeightVelocity V hV

@[simp] theorem reflectedUpperVerticalGraph_path (P V : ℝ → ℂ)
    (hP : ContinuousOn P (Ici (0:ℝ))) (hReal : (P 0).im=0)
    (hIm : ∀ y,0 ≤ y → (P y).im=y)
    (hDeriv : ∀ y,0 < y → HasDerivAt P (V y) y)
    (hZero : HasDerivWithinAt P (V 0) (Ioi (0:ℝ)) 0)
    (hV : ∀ a b,IntervalIntegrable V volume a b) :
    (reflectedUpperVerticalGraph P V hP hReal hIm hDeriv hZero hV).path=reflectedUpperHeightPath P := rfl

@[simp] theorem reflectedUpperVerticalGraph_velocity (P V : ℝ → ℂ)
    (hP : ContinuousOn P (Ici (0:ℝ))) (hReal : (P 0).im=0)
    (hIm : ∀ y,0 ≤ y → (P y).im=y)
    (hDeriv : ∀ y,0 < y → HasDerivAt P (V y) y)
    (hZero : HasDerivWithinAt P (V 0) (Ioi (0:ℝ)) 0)
    (hV : ∀ a b,IntervalIntegrable V volume a b) :
    (reflectedUpperVerticalGraph P V hP hReal hIm hDeriv hZero hV).velocity=reflectedUpperHeightVelocity V := rfl

end
end AggarwalHuang
