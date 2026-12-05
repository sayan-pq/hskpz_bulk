module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The midpoint shift on finite vectors with a zero anchor -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped Matrix ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The positions are numbered starting after the initial zero. -/
@[expose] def matsumotoYorMidpointExtend {n : ℕ} (z : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : 0 < i ∧ i ≤ n then z ⟨i-1,by omega⟩ else 0

@[simp] theorem matsumotoYorMidpointExtend_zero {n : ℕ} (z : Fin n → ℝ) :
    matsumotoYorMidpointExtend z 0 = 0 := by simp [matsumotoYorMidpointExtend]

@[simp] theorem matsumotoYorMidpointExtend_succ {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    matsumotoYorMidpointExtend z (i.val+1) = z i := by
  simp [matsumotoYorMidpointExtend, Nat.succ_le_of_lt i.isLt]

theorem matsumotoYorMidpointMass_congr (d p q : ℕ → ℝ) {n : ℕ}
    (h : ∀ i ≤ n, p i = q i) : matsumotoYorMidpointMass d p n = matsumotoYorMidpointMass d q n := by
  unfold matsumotoYorMidpointMass
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [h i hi'.le,h (i+1) hi']

/-- The finite midpoint shift obtained after eliminating the zero
coordinate from the path vector. -/
@[expose] def matsumotoYorMidpointVectorShift {n : ℕ} (d : ℕ → ℝ) (c : ℝ)
    (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  matsumotoYorMidpointShift d (matsumotoYorMidpointExtend z) c (i.val+1)

theorem measurable_matsumotoYorMidpointVectorShift {n : ℕ} (d : ℕ → ℝ) (c : ℝ) :
    Measurable (matsumotoYorMidpointVectorShift d c : (Fin n → ℝ) → Fin n → ℝ) := by
  have h (i : ℕ) : Measurable (fun z : Fin n → ℝ ↦ matsumotoYorMidpointExtend z i) := by
    classical
    unfold matsumotoYorMidpointExtend
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have hM (i : ℕ) : Measurable (fun z : Fin n → ℝ ↦ matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i) :=
    Finset.measurable_sum _ fun j _ ↦ (((h j).add (h (j+1))).exp.const_mul (d j))
  exact Measurable.of_eval fun i ↦ (h (i.val+1)).sub
    ((((hM (i.val+1)).const_mul c).const_add 1).log)

theorem matsumotoYorMidpointExtend_vectorShift {n i : ℕ} (d : ℕ → ℝ) (c : ℝ)
    (z : Fin n → ℝ) (hi : i ≤ n) :
    matsumotoYorMidpointExtend (matsumotoYorMidpointVectorShift d c z) i =
      matsumotoYorMidpointShift d (matsumotoYorMidpointExtend z) c i := by
  cases i with
  | zero => simp [matsumotoYorMidpointShift,matsumotoYorMidpointMass]
  | succ i =>
    let j : Fin n := ⟨i,hi⟩
    change matsumotoYorMidpointExtend (matsumotoYorMidpointVectorShift d c z) (j.val+1) =
      matsumotoYorMidpointShift d (matsumotoYorMidpointExtend z) c (j.val+1)
    rw [matsumotoYorMidpointExtend_succ]
    rfl

theorem matsumotoYorMidpointMass_vectorShift {n i : ℕ} (d : ℕ → ℝ) (c : ℝ)
    (z : Fin n → ℝ) (hi : i ≤ n)
    (h : ∀ j ≤ i, 0 < 1+c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) j) :
    matsumotoYorMidpointMass d (matsumotoYorMidpointExtend (matsumotoYorMidpointVectorShift d c z)) i =
      matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i /
      (1+c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i) := by
  rw [matsumotoYorMidpointMass_congr d _ _ (fun j hj ↦
    matsumotoYorMidpointExtend_vectorShift d c z (hj.trans hi))]
  exact matsumotoYorMidpointMass_shift d _ c i h

theorem matsumotoYorMidpointVectorShift_inverse {n : ℕ} (d : ℕ → ℝ) (c : ℝ) (z : Fin n → ℝ)
    (h : ∀ i ≤ n, 0 < 1+c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i) :
    matsumotoYorMidpointVectorShift d (-c) (matsumotoYorMidpointVectorShift d c z) = z := by
  funext i
  calc
    _ = matsumotoYorMidpointShift d (matsumotoYorMidpointShift d (matsumotoYorMidpointExtend z) c)
        (-c) (i.val+1) := by
      change matsumotoYorMidpointExtend (matsumotoYorMidpointVectorShift d c z) (i.val+1) -
        log (1 + -c*matsumotoYorMidpointMass d
          (matsumotoYorMidpointExtend (matsumotoYorMidpointVectorShift d c z)) (i.val+1)) = _
      rw [matsumotoYorMidpointExtend_vectorShift d c z i.isLt,
        matsumotoYorMidpointMass_congr d _ _ (fun j hj ↦
          matsumotoYorMidpointExtend_vectorShift d c z (hj.trans i.isLt))]
      rfl
    _ = _ := by
      rw [matsumotoYorMidpointShift_inverse d _ c _ (fun j hj ↦ h j (hj.trans i.isLt)),
        matsumotoYorMidpointExtend_succ]

theorem monotone_matsumotoYorMidpointMass (d p : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) :
    Monotone (matsumotoYorMidpointMass d p) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [matsumotoYorMidpointMass_succ]
  exact le_add_of_nonneg_right (mul_nonneg (hd n) (exp_pos _).le)

/-- The inverse shift is defined on the vectors whose terminal inverse
denominator is positive. -/
@[expose] def matsumotoYorMidpointDomain {n : ℕ} (d : ℕ → ℝ) (c : ℝ) : Set (Fin n → ℝ) :=
  {z | 0 < 1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) n}

theorem mapsTo_matsumotoYorMidpointVectorShift {n : ℕ} (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ) (hc : 0 ≤ c) :
    MapsTo (matsumotoYorMidpointVectorShift (n := n) d c) univ (matsumotoYorMidpointDomain d c) := by
  intro z _
  let A := matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) n
  have h : ∀ i ≤ n, 0 < 1+c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i :=
    fun _ _ ↦ add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (matsumotoYorMidpointMass_nonneg d _ hd _))
  change 0 < 1-c*matsumotoYorMidpointMass d
    (matsumotoYorMidpointExtend (matsumotoYorMidpointVectorShift d c z)) n
  rw [matsumotoYorMidpointMass_vectorShift d c z le_rfl h]
  change 0 < 1-c*(A/(1+c*A))
  have hA : 0 < 1+c*A := h n le_rfl
  rw [show 1-c*(A/(1+c*A)) = (1+c*A)⁻¹ by field_simp; ring]
  exact inv_pos.mpr hA

theorem matsumotoYorMidpointDomain_pos {n : ℕ} (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ) (hc : 0 ≤ c) {z : Fin n → ℝ} (hz : z ∈ matsumotoYorMidpointDomain d c) :
    ∀ i ≤ n, 0 < 1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i := by
  intro i hi
  refine lt_of_lt_of_le hz (sub_le_sub_left ?_ _)
  exact mul_le_mul_of_nonneg_left (monotone_matsumotoYorMidpointMass d _ hd hi) hc

theorem injOn_matsumotoYorMidpointVectorShift_neg {n : ℕ} (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ) (hc : 0 ≤ c) :
    InjOn (matsumotoYorMidpointVectorShift (n := n) d (-c)) (matsumotoYorMidpointDomain d c) := by
  have h (z : Fin n → ℝ) (hz : z ∈ matsumotoYorMidpointDomain d c) :
      matsumotoYorMidpointVectorShift d c (matsumotoYorMidpointVectorShift d (-c) z) = z := by
    have hp : ∀ i ≤ n, 0 < 1 + -c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i := by
      simpa only [sub_eq_add_neg,neg_mul] using matsumotoYorMidpointDomain_pos d hd c hc hz
    simpa only [neg_neg] using matsumotoYorMidpointVectorShift_inverse d (-c) z hp
  intro z hz w hw H
  rw [←h z hz,←h w hw,H]

theorem image_matsumotoYorMidpointVectorShift_neg {n : ℕ} (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ) (hc : 0 ≤ c) :
    matsumotoYorMidpointVectorShift d (-c) '' matsumotoYorMidpointDomain (n := n) d c = univ := by
  refine eq_univ_of_forall fun z ↦ ⟨matsumotoYorMidpointVectorShift d c z,
    mapsTo_matsumotoYorMidpointVectorShift d hd c hc (mem_univ _),?_⟩
  exact matsumotoYorMidpointVectorShift_inverse d c z (fun i _ ↦
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (matsumotoYorMidpointMass_nonneg d _ hd i)))

end HalfSpaceKPZ.Polymer
