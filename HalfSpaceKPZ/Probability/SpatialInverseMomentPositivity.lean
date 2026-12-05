module

public import HalfSpaceKPZ.Probability.PositivityUpgrade
public import HalfSpaceKPZ.Probability.DyadicCover
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Simultaneous positivity of a Hölder version on a bounded real interval -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- A positive Hölder exponent and compact-uniform inverse moments of every
integer order give positivity at every point of the interval on one event. -/
theorem ae_forall_pos_on_Icc_of_holder_of_inversePowerMoments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b α : ℝ} (hab : a ≤ b) (hα : 0 < α) (X : Icc a b → Ω → ℝ)
    (hm : ∀ x, AEMeasurable (X x) μ)
    (hInv : ∀ q : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x,
      inversePowerMoment μ (q:ℝ) (X x) ≤ C)
    (hHolder : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Icc a b,
      dist x y ≤ 1 → |X x ω-X y ω| ≤ C * dist x y ^ α) :
    ∀ᵐ ω ∂μ, ∀ x, 0 < X x ω := by
  let U := Icc a b
  let _ : Nonempty U := ⟨⟨a,le_rfl,hab⟩⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (max |a| |b|)
  let E (x : U) : Fin 1 → ℝ := fun _ ↦ x.val
  have hE : Isometry E := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_pi_def]
    simp [E]
    rfl
  have hBound (x : U) (i : Fin 1) : |E x i| ≤ K := by
    have h₁ : |a| ≤ (K:ℝ) := (le_max_left _ _).trans hK.le
    have h₂ : |b| ≤ (K:ℝ) := (le_max_right _ _).trans hK.le
    exact abs_le.mpr ⟨((abs_le.mp h₁).1).trans x.property.1,x.property.2.trans (abs_le.mp h₂).2⟩
  obtain ⟨grid,pick,hCover⟩ := exists_geometricGrids_of_isometry E hE K hBound
  obtain ⟨q,hq⟩ := exists_nat_gt (4/α)
  obtain ⟨C,hC,hqInv⟩ := hInv q
  let r (n : ℕ) := (1/2:ℝ)^n
  let s (n : ℕ) := ((1/2:ℝ)^(α/2))^n
  have hs (n : ℕ) : 0 < s n := by dsimp only [s]; positivity
  have hr (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hRatio : Tendsto (fun n ↦ r n ^ α / s n) atTop (𝓝 0) := by
    have hEq (n : ℕ) : r n ^ α / s n = s n := by
      dsimp only [r,s]
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (n:ℝ),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),← div_pow,
        ← Real.rpow_sub (by norm_num : (0:ℝ) < 1/2)]
      rw [show α-α/2 = α/2 by ring]
    simp_rw [hEq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (half_pos hα))
  have hPow (n : ℕ) : (s n)^q ≤ ((1/2:ℝ)^2)^n := by
    dsimp only [s]
    rw [← pow_mul,Nat.mul_comm n q,pow_mul,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    have hBase : (1/2:ℝ)^(α/2*(q:ℝ)) ≤ (1/2:ℝ)^(2:ℕ) := by
      rw [← Real.rpow_natCast (1/2:ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by nlinarith only [(div_lt_iff₀ hα).mp hq])
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hBase _
  let M (n : ℕ) := C.toReal*(2*K+1) * (1/2:ℝ)^n
  have hM₀ (n : ℕ) : 0 ≤ M n := by dsimp only [M]; positivity
  have hM : Summable M := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hGridTail (n : ℕ) (j : Fin ((2*K+1)^1*(2^1)^n)) :
      μ {ω | X (grid n j) ω ≤ s n} ≤ C * ENNReal.ofReal (((1/2:ℝ)^2)^n) :=
    (measure_le_of_inversePowerMoment (hm _) q (hs n)).trans
      (mul_le_mul' (hqInv _) (by rw [← ENNReal.ofReal_pow (hs n).le]; exact ENNReal.ofReal_le_ofReal (hPow n)))
  have hSum (n : ℕ) : (∑' j, μ {ω | X (grid n j) ω ≤ s n}) ≤ ENNReal.ofReal (M n) := by
    refine (_root_.tsum_le_tsum (hGridTail n)).trans_eq ?_
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_toReal hC,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [M]
    push_cast
    simp only [pow_one]
    have hp : (2:ℝ)^n * ((1/2:ℝ)^2)^n = (1/2:ℝ)^n := by rw [← mul_pow]; norm_num
    rw [← hp]
    ring
  have hFin : (∑' n, ∑' j, μ {ω | X (grid n j) ω ≤ s n}) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg hM₀ hM]; exact ENNReal.ofReal_ne_top)
      (_root_.tsum_le_tsum hSum)
  have h := ae_forall_pos_of_holder_of_grids (X := X) univ grid r s α hα.le hs hr
    (fun _ _ ↦ mem_univ _) (fun n x _ ↦ ⟨pick n x,hCover n x⟩)
    (hHolder.mono fun _ ⟨B,hB,h⟩ ↦ ⟨B,hB,fun x _ y _ ↦ h x y⟩) hRatio hFin
  exact h.mono fun _ h x ↦ h x (mem_univ _)

end HalfSpaceKPZ
