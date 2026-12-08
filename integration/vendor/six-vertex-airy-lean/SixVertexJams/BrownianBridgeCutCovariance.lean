import SixVertexJams.BrownianBridgeEndpoint

/-!
# Covariance calculations for cutting an interior Brownian bridge segment
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory
open scoped BigOperators

noncomputable section

/-- Affine reparametrization of the unit interval onto `[a,b]`. -/
def bridgeCutTime (a b : UnitTime) (hab : a ≤ b) : C(UnitTime, UnitTime) :=
  ⟨fun u => ⟨(a : ℝ) + ((b : ℝ) - a) * (u : ℝ),
      add_nonneg a.property.1 (mul_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)) u.property.1),
      (show (a : ℝ) + ((b : ℝ) - a) * (u : ℝ) ≤ b by
        have h := mul_le_of_le_one_right (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)) u.property.2
        linarith).trans b.property.2⟩,
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩

@[simp] theorem bridgeCutTime_coe (a b : UnitTime) (hab : a ≤ b) (u : UnitTime) :
    (bridgeCutTime a b hab u : ℝ) = (a : ℝ) + ((b : ℝ) - a) * (u : ℝ) := rfl

@[simp] theorem bridgeCutTime_zero (a b : UnitTime) (hab : a ≤ b) :
    bridgeCutTime a b hab unitTimeZero = a := by
  apply Subtype.ext
  change (a : ℝ) + ((b : ℝ) - a) * 0 = a
  ring

@[simp] theorem bridgeCutTime_one (a b : UnitTime) (hab : a ≤ b) :
    bridgeCutTime a b hab unitTimeOne = b := by
  apply Subtype.ext
  change (a : ℝ) + ((b : ℝ) - a) * 1 = b
  ring

theorem bridgeCutTime_bounds (a b : UnitTime) (hab : a ≤ b) (u : UnitTime) :
    a ≤ bridgeCutTime a b hab u ∧ bridgeCutTime a b hab u ≤ b := by
  change (a : ℝ) ≤ (a : ℝ) + ((b : ℝ) - a) * (u : ℝ) ∧ _ ≤ (b : ℝ)
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)) u.property.1]
  · change (a : ℝ) + ((b : ℝ) - a) * (u : ℝ) ≤ (b : ℝ)
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)) u.property.2]

theorem bridgeCutTime_monotone (a b : UnitTime) (hab : a ≤ b) :
    Monotone (bridgeCutTime a b hab) := by
  intro s t h
  change (a : ℝ) + ((b : ℝ) - a) * (s : ℝ) ≤ (a : ℝ) + ((b : ℝ) - a) * (t : ℝ)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (t : ℝ) from h) (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab))) _

/-- Time-normalized restriction without spatial rescaling. -/
def bridgeCutPath (a b : UnitTime) (hab : a ≤ b) (p : UnitPath) : UnitPath :=
  p.comp (bridgeCutTime a b hab)

theorem continuous_bridgeCutPath (a b : UnitTime) (hab : a ≤ b) :
    Continuous (bridgeCutPath a b hab) := ContinuousMap.continuous_precomp _

theorem continuous_unitChord : Continuous (fun p : ℝ × ℝ => unitChord p.1 p.2) := by
  unfold unitChord
  apply Continuous.add
  · exact ContinuousMap.continuous_const'.comp continuous_fst
  · exact (continuous_snd.sub continuous_fst).smul continuous_const

/-- Restrict a path and subtract the chord between the two observed endpoints. -/
def bridgeCutResidual (a b : UnitTime) (hab : a ≤ b) (p : UnitPath) : UnitPath :=
  bridgeCutPath a b hab p - unitChord (p a) (p b)

theorem continuous_bridgeCutResidual (a b : UnitTime) (hab : a ≤ b) :
    Continuous (bridgeCutResidual a b hab) :=
  (continuous_bridgeCutPath a b hab).sub
    (continuous_unitChord.comp ((continuous_eval_const (x := a)).prodMk (continuous_eval_const (x := b))))

/-- The three evaluations used by the centered restriction at time `u`. -/
def bridgeCutAtoms (a b : UnitTime) (hab : a ≤ b) (u : UnitTime) : Fin 3 → UnitTime :=
  ![bridgeCutTime a b hab u, a, b]

def bridgeCutCoefficients (u : UnitTime) : Fin 3 → ℝ :=
  ![1, (u : ℝ) - 1, -(u : ℝ)]

theorem bridgeCutResidual_eval (a b : UnitTime) (hab : a ≤ b) (p : UnitPath) (u : UnitTime) :
    bridgeCutResidual a b hab p u =
      ∑ j : Fin 3, bridgeCutCoefficients u j * p (bridgeCutAtoms a b hab u j) := by
  simp [bridgeCutResidual, bridgeCutPath, unitChord_apply, bridgeCutAtoms, bridgeCutCoefficients,
    Fin.sum_univ_three]
  ring

def bridgeCovariance (s t : UnitTime) : ℝ :=
  min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)

theorem bridgeCovariance_comm (s t : UnitTime) :
    bridgeCovariance s t = bridgeCovariance t s := by
  rw [bridgeCovariance, bridgeCovariance, min_comm, mul_comm]

theorem sum_bridgeCutCoefficients_affine (a b : UnitTime) (hab : a ≤ b) (u : UnitTime)
    (x y : ℝ) :
    (∑ j : Fin 3, bridgeCutCoefficients u j * unitChord x y (bridgeCutAtoms a b hab u j)) = 0 := by
  simp [bridgeCutAtoms, bridgeCutCoefficients, Fin.sum_univ_three, unitChord_apply]
  ring

theorem sum_bridgeCutCoefficients_covariance_outer (a b : UnitTime) (hab : a ≤ b) (u v : UnitTime)
    (hv : v ≤ a ∨ b ≤ v) :
    (∑ j : Fin 3, bridgeCutCoefficients u j * bridgeCovariance v (bridgeCutAtoms a b hab u j)) = 0 := by
  have hb := bridgeCutTime_bounds a b hab u
  rcases hv with hv | hv
  · have h₀ : (v : ℝ) ≤ (bridgeCutTime a b hab u : ℝ) := hv.trans hb.1
    have h₁ : (v : ℝ) ≤ (a : ℝ) := hv
    have h₂ : (v : ℝ) ≤ (b : ℝ) := hv.trans hab
    simp [bridgeCutAtoms, bridgeCutCoefficients, Fin.sum_univ_three, bridgeCovariance,
      min_eq_left h₀, min_eq_left h₁, min_eq_left h₂, -bridgeCutTime_coe]
    simp only [bridgeCutTime_coe]
    ring
  · have h₀ : (bridgeCutTime a b hab u : ℝ) ≤ (v : ℝ) := hb.2.trans hv
    have h₁ : (a : ℝ) ≤ (v : ℝ) := hab.trans hv
    have h₂ : (b : ℝ) ≤ (v : ℝ) := hv
    simp [bridgeCutAtoms, bridgeCutCoefficients, Fin.sum_univ_three, bridgeCovariance,
      min_eq_right h₀, min_eq_right h₁, min_eq_right h₂, -bridgeCutTime_coe]
    simp only [bridgeCutTime_coe]
    ring

theorem sum_bridgeCutCoefficients_covariance_inner (a b : UnitTime) (hab : a ≤ b) (u v : UnitTime) :
    (∑ i : Fin 3, ∑ j : Fin 3, (bridgeCutCoefficients u i * bridgeCutCoefficients v j) *
      bridgeCovariance (bridgeCutAtoms a b hab u i) (bridgeCutAtoms a b hab v j)) =
      ((b : ℝ) - a) * bridgeCovariance u v := by
  have hu := bridgeCutTime_bounds a b hab u
  have hv := bridgeCutTime_bounds a b hab v
  have hA : (a : ℝ) ≤ (b : ℝ) := hab
  have hu₀ : (a : ℝ) ≤ (bridgeCutTime a b hab u : ℝ) := hu.1
  have hu₁ : (bridgeCutTime a b hab u : ℝ) ≤ (b : ℝ) := hu.2
  have hv₀ : (a : ℝ) ≤ (bridgeCutTime a b hab v : ℝ) := hv.1
  have hv₁ : (bridgeCutTime a b hab v : ℝ) ≤ (b : ℝ) := hv.2
  by_cases h : (u : ℝ) ≤ (v : ℝ)
  · have ht : (bridgeCutTime a b hab u : ℝ) ≤ (bridgeCutTime a b hab v : ℝ) :=
      bridgeCutTime_monotone a b hab h
    simp [bridgeCutAtoms, bridgeCutCoefficients, Fin.sum_univ_three, bridgeCovariance,
      min_eq_left h, min_eq_left ht, min_eq_left hA, min_eq_right hA,
      min_eq_right hu₀, min_eq_left hu₁, min_eq_left hv₀, min_eq_right hv₁,
      -bridgeCutTime_coe]
    simp only [bridgeCutTime_coe]
    ring
  · have h' := le_of_not_ge h
    have ht : (bridgeCutTime a b hab v : ℝ) ≤ (bridgeCutTime a b hab u : ℝ) :=
      bridgeCutTime_monotone a b hab h'
    simp [bridgeCutAtoms, bridgeCutCoefficients, Fin.sum_univ_three, bridgeCovariance,
      min_eq_right h', min_eq_right ht, min_eq_left hA, min_eq_right hA,
      min_eq_right hu₀, min_eq_left hu₁, min_eq_left hv₀, min_eq_right hv₁,
      -bridgeCutTime_coe]
    simp only [bridgeCutTime_coe]
    ring

end

end SixVertexJams.Brownian
