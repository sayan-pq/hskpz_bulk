module

public import HalfSpaceKPZ.Polymer.AiryCompactRepulsionCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring

/-! # Excluding simultaneous collisions from cubic spatial repulsion -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_timeMesh_point (a t : ℝ) (ht : t ∈ Icc a (a+1)) (n : ℕ) :
    ∃ j : Fin (n+2), a+(j.val:ℝ)/(n+1:ℝ) ∈ Icc a (a+1) ∧
      |a+(j.val:ℝ)/(n+1:ℝ)-t| ≤ ((n+1:ℝ))⁻¹ := by
  let N : ℝ := (n:ℝ)+1
  have hN : 0 < N := by positivity
  let j := ⌊(t-a)*N⌋₊
  have hLo : (j:ℝ) ≤ (t-a)*N := Nat.floor_le (mul_nonneg (sub_nonneg.mpr ht.1) hN.le)
  have hHi : (t-a)*N < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : (j:ℝ) ≤ N := hLo.trans (by
    calc
      (t-a)*N ≤ 1*N := mul_le_mul_of_nonneg_right (by linarith [ht.2]) hN.le
      _ = N := one_mul _)
  have hj' : j < n+2 := Nat.lt_succ_of_le (by dsimp only [N] at hj; exact_mod_cast hj)
  refine ⟨⟨j,hj'⟩,⟨?_,?_⟩,?_⟩
  · exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hN.le)
  · have h : (j:ℝ)/N ≤ 1 := (div_le_iff₀ hN).mpr (by simpa only [one_mul] using hj)
    linarith
  · change |a+(j:ℝ)/N-t| ≤ N⁻¹
    have hle : (j:ℝ)/N ≤ t-a := (div_le_iff₀ hN).mpr hLo
    have hlt : t-a < ((j:ℝ)+1)/N := (lt_div_iff₀ hN).mpr hHi
    rw [add_div,one_div] at hlt
    exact abs_le.mpr ⟨by linarith,by linarith [inv_nonneg.mpr hN.le]⟩

private theorem timeMesh_collision_bound_tendsto {α K C : ℝ} (hα : (1/3:ℝ) < α)
    (hK : 0 ≤ K) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ ↦ ((n:ℝ)+2)*C*((2*K+1)*((n:ℝ)+1)^(-α))^3) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hT := ((tendsto_rpow_neg_atTop (show 0 < 3*α-1 by linarith)).comp hN).const_mul (2*C*(2*K+1)^3)
  rw [mul_zero] at hT
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hT
  change ((n:ℝ)+2)*C*((2*K+1)*((n:ℝ)+1)^(-α))^3 ≤
    2*C*(2*K+1)^3*((n:ℝ)+1)^(-(3*α-1))
  let N : ℝ := (n:ℝ)+1
  have hN₀ : 0 < N := by positivity
  change ((n:ℝ)+2)*C*((2*K+1)*N^(-α))^3 ≤ 2*C*(2*K+1)^3*N^(-(3*α-1))
  calc
    _ ≤ (2*N)*C*((2*K+1)*N^(-α))^3 := by
      gcongr
      unfold N
      linarith [Nat.cast_nonneg (α := ℝ) n]
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hN₀.le]
      norm_num only [Nat.cast_ofNat]
      rw [show -(3*α-1) = 1+(-α)*3 by ring,Real.rpow_add hN₀,Real.rpow_one]
      ring

/-- On a unit interval, the event of a collision while the two curves
satisfy fixed spatial and Hölder bounds has measure zero. -/
theorem measure_collision_on_unitInterval_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ → ℝ) (a : ℝ) {α K : ℝ}
    (hα : (1/3:ℝ) < α) (hK : 0 ≤ K) {L H C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hRep : ∀ t ∈ Icc a (a+1), ∀ r : ℝ, 0 < r → 3*r ≤ δ →
      μ.real {ω | X ω t ∈ Icc L H ∧ Y ω t ∈ Icc L H ∧ |X ω t-Y ω t| < r} ≤ C*r^3) :
    μ {ω | (∃ t ∈ Icc a (a+1), X ω t = Y ω t) ∧
      (∀ t ∈ Icc a (a+1), X ω t ∈ Icc L H ∧ Y ω t ∈ Icc L H) ∧
      (∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1),
        |X ω s-X ω t| ≤ K*Real.rpow |s-t| α ∧ |Y ω s-Y ω t| ≤ K*Real.rpow |s-t| α)} = 0 := by
  let E : Set Ω := {ω | (∃ t ∈ Icc a (a+1), X ω t = Y ω t) ∧
      (∀ t ∈ Icc a (a+1), X ω t ∈ Icc L H ∧ Y ω t ∈ Icc L H) ∧
      (∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1),
        |X ω s-X ω t| ≤ K*Real.rpow |s-t| α ∧ |Y ω s-Y ω t| ≤ K*Real.rpow |s-t| α)}
  change μ E = 0
  apply (measureReal_eq_zero_iff (μ := μ) (s := E)).mp
  let r (n : ℕ) := (2*K+1)*((n:ℝ)+1)^(-α)
  have hPos (n : ℕ) : 0 < r n := by
    unfold r
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hR : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop (show 0 < α by linarith)).comp hN).const_mul (2*K+1)
  have hSmall : ∀ᶠ n in atTop, 3*r n ≤ δ :=
    ((hR.const_mul 3).eventually_lt_const (by simpa using hδ)).mono fun _ h ↦ h.le
  have hBound : ∀ᶠ n : ℕ in atTop, μ.real E ≤ ((n:ℝ)+2)*C*(r n)^3 := by
    filter_upwards [hSmall] with n hn
    let s (j : Fin (n+2)) := a+(j.val:ℝ)/(n+1:ℝ)
    let A (j : Fin (n+2)) := {ω | X ω (s j) ∈ Icc L H ∧ Y ω (s j) ∈ Icc L H ∧
      |X ω (s j)-Y ω (s j)| < r n}
    have hs (j : Fin (n+2)) : s j ∈ Icc a (a+1) := by
      have hN₀ : 0 < (n:ℝ)+1 := by positivity
      have hj : (j.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
      have h₁ : (j.val:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ hN₀).mpr (by simpa using hj)
      exact ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hN₀.le),by dsimp [s]; linarith⟩
    have hCover : E ⊆ ⋃ j, A j := by
      intro ω hω
      obtain ⟨⟨t,ht,hEq⟩,hSp,hHölder⟩ := hω
      obtain ⟨j,hj,hd⟩ := exists_timeMesh_point a t ht n
      have hD : |s j-t|^α ≤ ((n:ℝ)+1)^(-α) := by
        rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) hd (by linarith)
      have hXY := hHölder (s j) hj t ht
      have hTri : |X ω (s j)-Y ω (s j)| ≤ |X ω (s j)-X ω t|+|Y ω (s j)-Y ω t| := by
        rw [show X ω (s j)-Y ω (s j) = (X ω (s j)-X ω t)+(Y ω t-Y ω (s j)) by linarith,hEq]
        exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (Y ω t)])
      have hPower := mul_le_mul_of_nonneg_left hD hK
      have hPos' : 0 < ((n:ℝ)+1)^(-α) := Real.rpow_pos_of_pos (by positivity) _
      have hClose : |X ω (s j)-Y ω (s j)| < r n := by
        apply (hTri.trans (add_le_add (hXY.1.trans hPower) (hXY.2.trans hPower))).trans_lt
        unfold r
        nlinarith
      exact mem_iUnion.mpr ⟨j,(hSp _ hj).1,(hSp _ hj).2,hClose⟩
    calc
      μ.real E ≤ ∑ j, μ.real (A j) := (measureReal_mono hCover).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _j : Fin (n+2), C*(r n)^3 := Finset.sum_le_sum (fun j _ ↦ hRep (s j) (hs j) _ (hPos n) hn)
      _ = _ := by simp [Nat.cast_add,mul_assoc]
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (timeMesh_collision_bound_tendsto hα hK hC) hBound) ENNReal.toReal_nonneg

/-- Random finite Hölder constants and bounded path ranges on the unit
interval suffice to exclude collisions under the uniform cubic gap bound. -/
theorem ae_ne_on_unitInterval_of_holder_repulsion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ → ℝ) (a : ℝ) {α : ℝ} (hα : 1/3 < α)
    (hRange : ∀ᵐ ω ∂μ, ∃ M : ℕ, ∀ t ∈ Icc a (a+1),
      X ω t ∈ Icc (-(M:ℝ)) M ∧ Y ω t ∈ Icc (-(M:ℝ)) M)
    (hHolder : ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1),
      |X ω s-X ω t| ≤ (K:ℝ)*Real.rpow |s-t| α ∧ |Y ω s-Y ω t| ≤ (K:ℝ)*Real.rpow |s-t| α)
    (hRep : ∀ M : ℕ, ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t ∈ Icc a (a+1), ∀ r : ℝ,
      0 < r → 3*r ≤ δ → μ.real {ω | X ω t ∈ Icc (-(M:ℝ)) M ∧
        Y ω t ∈ Icc (-(M:ℝ)) M ∧ |X ω t-Y ω t| < r} ≤ C*r^3) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc a (a+1), X ω t ≠ Y ω t := by
  let E (M K : ℕ) : Set Ω := {ω | (∃ t ∈ Icc a (a+1), X ω t = Y ω t) ∧
    (∀ t ∈ Icc a (a+1), X ω t ∈ Icc (-(M:ℝ)) M ∧ Y ω t ∈ Icc (-(M:ℝ)) M) ∧
    (∀ s ∈ Icc a (a+1), ∀ t ∈ Icc a (a+1),
      |X ω s-X ω t| ≤ (K:ℝ)*Real.rpow |s-t| α ∧ |Y ω s-Y ω t| ≤ (K:ℝ)*Real.rpow |s-t| α)}
  have hZero (M K : ℕ) : μ (E M K) = 0 := by
    obtain ⟨C,δ,hC,hδ,h⟩ := hRep M
    exact measure_collision_on_unitInterval_eq_zero μ X Y a hα (Nat.cast_nonneg K) hC hδ h
  have hAvoid (M K : ℕ) : ∀ᵐ ω ∂μ, ω ∉ E M K := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hZero M K
  filter_upwards [hRange,hHolder,ae_all_iff.mpr (fun M ↦ ae_all_iff.mpr (hAvoid M))] with ω hR hH hA
  obtain ⟨M,hM⟩ := hR
  obtain ⟨K,hK⟩ := hH
  exact fun t ht he ↦ hA M K ⟨⟨t,ht,he⟩,hM,hK⟩

end HalfSpaceKPZ.Polymer
