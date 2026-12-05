module

public import HalfSpaceKPZ.Polymer.OUConfigurationMaximumIncrement

/-! # Coordinate observables of a labelled OU configuration -/

noncomputable section

public section

open Filter Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The normalized displacement of a real observable under independent
Gaussian OU interpolation. -/
@[expose] def ouNormalizedObservableIncrement {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (d : ℝ) (x z : Fin (n+1) → ℝ) : ℝ :=
  (f (ouIncrementConfiguration d x z)-f x)/ouIncrementScale d

/-- Properties of an order statistic needed for the rank-uniform OU moment
argument. Coordinate selection may change at collisions. -/
structure OUCoordinateObservable (n : ℕ) where
  observe : (Fin (n+1) → ℝ) → ℝ
  measurable : Measurable observe
  permutation (x : Fin (n+1) → ℝ) (σ : Equiv.Perm (Fin (n+1))) : observe (x ∘ σ) = observe x
  isCoordinate (x : Fin (n+1) → ℝ) : ∃ i, observe x = x i
  abs_sub_le (x y : Fin (n+1) → ℝ) (D : ℝ) :
    (∀ i, |x i-y i| ≤ D) → |observe x-observe y| ≤ D
  tendsto_normalizedIncrement (x z : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    Function.Injective x → observe x = x i →
    Tendsto (fun d ↦ ouNormalizedObservableIncrement observe d x z) (𝓝[>] (0:ℝ)) (𝓝 (z i))

/-- The interpolation envelope uses only the displacement bound of the observable. -/
theorem abs_ouNormalizedObservableIncrement_le {n : ℕ} (F : OUCoordinateObservable n) {d : ℝ}
    (hd : 0 < d) (hD : d ≤ 1) (x z : Fin (n+1) → ℝ) :
    |ouNormalizedObservableIncrement F.observe d x z| ≤ ∑ i, (|x i|+|z i|) := by
  let D := ∑ i, (|x i|+|z i|)
  have hs := ouIncrementScale_pos hd
  rw [ouNormalizedObservableIncrement,abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_comm]
  apply F.abs_sub_le
  intro i
  rw [ouIncrementConfiguration,add_sub_cancel_left,abs_mul,abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  calc
    _ ≤ |z i| + |d*x i| := abs_sub _ _
    _ = |z i| + d*|x i| := by rw [abs_mul,abs_of_pos hd]
    _ ≤ |x i|+|z i| := by
      linarith only [mul_le_of_le_one_left (abs_nonneg (x i)) hD]
    _ ≤ D := Finset.single_le_sum (f := fun j ↦ |x j|+|z j|)
      (fun j _ ↦ add_nonneg (abs_nonneg (x j)) (abs_nonneg (z j))) (Finset.mem_univ i)

/-- The largest coordinate is an observable of this kind. -/
@[expose] def ouMaximumObservable (n : ℕ) : OUCoordinateObservable n where
  observe := configurationMaximum
  measurable := measurable_configurationMaximum n
  permutation := configurationMaximum_perm
  isCoordinate x := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    exact ⟨i,hi⟩
  abs_sub_le := abs_configurationMaximum_sub_le
  tendsto_normalizedIncrement x z i hx hi := by
    apply tendsto_ouNormalizedMaximumIncrement x z i
    intro j hj
    have h := (configurationMaximum_le_iff x (configurationMaximum x)).mp le_rfl j
    exact lt_of_le_of_ne (h.trans_eq hi) (fun he ↦ hj (hx he))

end HalfSpaceKPZ.Polymer
