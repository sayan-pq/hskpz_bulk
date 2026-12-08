import SixVertexJams.GeometricRoundedMeshGeometry
import SixVertexJams.GeometricLPPMeshLimit

/-!
# The limiting rounded meshes exhaust the compact observation window
-/

namespace SixVertexJams.GeometricLPP

open Set Filter
open scoped Topology

noncomputable section

theorem roundedMeshLimitTime_mem_open {T : ℝ} (hT : 0 < T) (j : ℕ)
    (i : RoundedMeshLabel j) : roundedMeshLimitTime T j i ∈ Ioo (-T) T := by
  have hd := roundedMeshSpacing_pos hT j
  have hK (k : Fin (roundedMeshCount j)) : 0 ≤ (k.val : ℝ)*roundedMeshSpacing T j ∧
      (k.val : ℝ)*roundedMeshSpacing T j < T := by
    refine ⟨by positivity, ?_⟩
    calc
      _ < (roundedMeshCount j : ℝ) * roundedMeshSpacing T j :=
        mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) hd
      _ = T := roundedMeshCount_mul_spacing T j
  cases i with
  | inl k =>
    have := hK k
    exact ⟨by simp only [roundedMeshLimitTime, Sum.elim_inl]; linarith,
      by simp only [roundedMeshLimitTime, Sum.elim_inl]; linarith⟩
  | inr k =>
    have := hK k
    exact ⟨by simp only [roundedMeshLimitTime, Sum.elim_inr]; linarith, this.2⟩

def roundedMeshLimitPoint {T : ℝ} (hT : 0 < T) (j : ℕ) (i : RoundedMeshLabel j) :
    Icc (-T) T :=
  ⟨roundedMeshLimitTime T j i, Ioo_subset_Icc_self (roundedMeshLimitTime_mem_open hT j i)⟩

def roundedMeshWindowPoints {T : ℝ} (hT : 0 < T) (j : ℕ) : Finset (Icc (-T) T) :=
  Finset.univ.image (roundedMeshLimitPoint hT j)

theorem roundedMeshWindowPoints_nonempty {T : ℝ} (hT : 0 < T) (j : ℕ) :
    (roundedMeshWindowPoints hT j).Nonempty := by
  letI : NeZero (roundedMeshCount j) := ⟨(roundedMeshCount_pos j).ne'⟩
  exact ⟨roundedMeshLimitPoint hT j (Sum.inr 0),
    Finset.mem_image.mpr ⟨Sum.inr 0,Finset.mem_univ _,rfl⟩⟩

theorem roundedMeshWindowPoints_mono {T : ℝ} (hT : 0 < T) :
    Monotone (roundedMeshWindowPoints hT) := by
  apply monotone_nat_of_le_succ
  intro j x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  have hSize : roundedMeshCount (j+1) = 2 * roundedMeshCount j := by
    unfold roundedMeshCount
    rw [pow_succ, mul_comm]
  let f (k : Fin (roundedMeshCount j)) : Fin (roundedMeshCount (j+1)) :=
    ⟨2*k.val, hSize ▸ Nat.mul_lt_mul_of_pos_left k.isLt (by norm_num)⟩
  have hVal (k : Fin (roundedMeshCount j)) :
      ((f k).val : ℝ) * roundedMeshSpacing T (j+1) =
        (k.val : ℝ) * roundedMeshSpacing T j := by
    change ((2*k.val : ℕ) : ℝ) * (T * ((roundedMeshCount (j+1) : ℝ)⁻¹)) =
      (k.val : ℝ) * (T * ((roundedMeshCount j : ℝ)⁻¹))
    rw [hSize, Nat.cast_mul, Nat.cast_mul, mul_inv]
    push_cast
    ring
  refine Finset.mem_image.mpr ⟨i.map f f, Finset.mem_univ _, Subtype.ext ?_⟩
  cases i <;> simp only [roundedMeshLimitPoint, roundedMeshLimitTime, Sum.map_inl, Sum.map_inr,
    Sum.elim_inl, Sum.elim_inr, hVal]

theorem roundedMeshWindowPoints_dense {T : ℝ} (hT : 0 < T) :
    Dense (⋃ j, (roundedMeshWindowPoints hT j : Set (Icc (-T) T))) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hSpacing : Tendsto (roundedMeshSpacing T) atTop (𝓝 0) := by
    simpa only [roundedMeshSpacing, mul_zero] using tendsto_roundedMeshFraction_zero.const_mul T
  obtain ⟨j,hj⟩ := (hSpacing.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  let D := roundedMeshSpacing T j
  have hD := roundedMeshSpacing_pos hT j
  let u := |(x : ℝ)|/D
  have hu : 0 ≤ u := div_nonneg (abs_nonneg _) hD.le
  have hUC : u ≤ roundedMeshCount j := by
    apply (div_le_iff₀ hD).mpr
    rw [roundedMeshCount_mul_spacing]
    exact abs_le.mpr x.property
  let k := min ⌊u⌋₊ (roundedMeshCount j-1)
  have hk : k < roundedMeshCount j := by
    exact (min_le_right _ _).trans_lt (Nat.sub_lt (roundedMeshCount_pos j) (by decide))
  have hK₁ : (k:ℝ) ≤ u := by
    exact (show (k:ℝ) ≤ ⌊u⌋₊ by exact_mod_cast min_le_left _ _).trans (Nat.floor_le hu)
  have hK₂ : u ≤ (k:ℝ)+2 := by
    dsimp only [k]
    by_cases hh : ⌊u⌋₊ ≤ roundedMeshCount j-1
    · rw [min_eq_left hh]
      linarith only [Nat.lt_floor_add_one u]
    · rw [min_eq_right (le_of_not_ge hh)]
      have he : (roundedMeshCount j-1 : ℕ)+1 = roundedMeshCount j := by
        have := roundedMeshCount_pos j
        omega
      have he' : ((roundedMeshCount j-1 : ℕ) : ℝ)+1 = roundedMeshCount j := by exact_mod_cast he
      linarith
  let a : Fin (roundedMeshCount j) := ⟨k,hk⟩
  let i : RoundedMeshLabel j := if (x : ℝ) < 0 then Sum.inl a else Sum.inr a
  refine ⟨roundedMeshLimitPoint hT j i, mem_iUnion.mpr ⟨j,?_⟩,?_⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · change dist (x : ℝ) (roundedMeshLimitTime T j i) < ε
    have hv₁ : (k:ℝ)*D ≤ |(x:ℝ)| := (le_div_iff₀ hD).mp hK₁
    have hv₂ : |(x:ℝ)| ≤ ((k:ℝ)+2)*D := (div_le_iff₀ hD).mp hK₂
    rw [Real.dist_eq]
    change roundedMeshSpacing T j < ε/2 at hj
    unfold i
    split_ifs with hx
    · simp only [roundedMeshLimitTime, Sum.elim_inl] at *
      change |(x:ℝ) - -((k:ℝ)*D)| < ε
      rw [abs_of_neg hx] at hv₁ hv₂
      rw [abs_of_nonpos (by linarith only [hv₁])]
      nlinarith only [hv₂,hj]
    · simp only [roundedMeshLimitTime, Sum.elim_inr] at *
      change |(x:ℝ) - (k:ℝ)*D| < ε
      rw [abs_of_nonneg (le_of_not_gt hx)] at hv₁ hv₂
      rw [abs_of_nonneg (by linarith only [hv₁])]
      nlinarith only [hv₂,hj]

end

end SixVertexJams.GeometricLPP
