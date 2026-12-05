module

public import HalfSpaceKPZ.Probability.BrownianBridgeAssociation
import Mathlib.MeasureTheory.Function.Floor

/-! # Left endpoint grids on a compact bridge interval -/

public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- The `n+1` left endpoints of equal subdivisions of `[0,T]`. -/
@[expose] noncomputable def bridgeLeftGrid (T : ℝ≥0) (n : ℕ) (i : Fin (n+1)) : ℝ≥0 :=
  T*i.val/(n+1)

theorem monotone_bridgeLeftGrid (T : ℝ≥0) (n : ℕ) : Monotone (bridgeLeftGrid T n) := by
  intro i j hij
  unfold bridgeLeftGrid
  gcongr
  exact_mod_cast (show i.val ≤ j.val from hij)

theorem bridgeLeftGrid_zero (T : ℝ≥0) (n : ℕ) : bridgeLeftGrid T n 0 = 0 := by
  simp [bridgeLeftGrid]

theorem bridgeLeftGrid_lt {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (i : Fin (n+1)) :
    bridgeLeftGrid T n i < T := by
  have hT' : 0 < (T:ℝ) := hT
  have hi : (i.val:ℝ) < n+1 := by exact_mod_cast i.isLt
  show (bridgeLeftGrid T n i:ℝ) < (T:ℝ)
  simp only [bridgeLeftGrid,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  apply (div_lt_iff₀ (by positivity)).mpr
  simpa only [mul_comm] using mul_lt_mul_of_pos_left hi hT'

/-- Round a point down to a grid point, using the last cell at the right
endpoint. The definition is total on the positive half-line. -/
@[expose] noncomputable def bridgeLeftGridIndex (T : ℝ≥0) (n : ℕ) (y : ℝ≥0) : Fin (n+1) :=
  ⟨min n ⌊(y:ℝ)*(n+1)/(T:ℝ)⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem measurable_bridgeLeftGridIndex (T : ℝ≥0) (n : ℕ) : Measurable (bridgeLeftGridIndex T n) := by
  let F (j : ℕ) : Fin (n+1) := ⟨min n j,Nat.lt_succ_of_le (min_le_left _ _)⟩
  exact (measurable_of_countable F).comp (Nat.measurable_floor.comp ((measurable_subtypeVal.mul_const _).div_const _))

theorem bridgeLeftGrid_round_bounds {T : ℝ≥0} (hT : 0 < T) (n : ℕ) {y : ℝ≥0} (hy : y ≤ T) :
    let z := bridgeLeftGrid T n (bridgeLeftGridIndex T n y)
    (z:ℝ) ≤ y ∧ (y:ℝ)-(z:ℝ) ≤ (T:ℝ)/(n+1) := by
  let k := (bridgeLeftGridIndex T n y).val
  let q := (y:ℝ)*(n+1)/(T:ℝ)
  have hT' : 0 < (T:ℝ) := hT
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hqN : q ≤ n+1 := (div_le_iff₀ hT').mpr (by
    rw [mul_comm ((n:ℝ)+1)]
    exact mul_le_mul_of_nonneg_right (show (y:ℝ) ≤ T from hy) hN.le)
  have hk₁ : (k:ℝ) ≤ q := by
    have hk : k ≤ ⌊q⌋₊ := min_le_right _ _
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le hq₀)
  have hk₂ : q ≤ (k:ℝ)+1 := by
    by_cases h : n ≤ ⌊q⌋₊
    · exact hqN.trans_eq (by rw [show k = n from min_eq_left h])
    · exact (Nat.lt_floor_add_one q).le.trans_eq (by rw [show k = ⌊q⌋₊ from min_eq_right (le_of_not_ge h)])
  have hz : (bridgeLeftGrid T n (bridgeLeftGridIndex T n y):ℝ) = (T:ℝ)*k/(n+1) := by
    simp [bridgeLeftGrid,k]
  dsimp only
  rw [hz]
  have h₁ := (le_div_iff₀ hT').mp hk₁
  have h₂ := (div_le_iff₀ hT').mp hk₂
  exact ⟨(div_le_iff₀ hN).mpr (by linarith),
    (le_div_iff₀ hN).mpr (by field_simp; nlinarith)⟩

theorem tendsto_bridgeLeftGrid_round {T : ℝ≥0} (hT : 0 < T) {y : ℝ≥0} (hy : y ≤ T) :
    Tendsto (fun n ↦ bridgeLeftGrid T n (bridgeLeftGridIndex T n y)) atTop (𝓝 y) := by
  rw [← NNReal.tendsto_coe]
  have hN := tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ ↦ (y:ℝ)-(T:ℝ)/(n+1)) atTop (𝓝 (y:ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (y:ℝ))).sub
      ((tendsto_inv_atTop_zero.comp hN).const_mul (T:ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    (Eventually.of_forall fun n ↦ by linarith [(bridgeLeftGrid_round_bounds hT n hy).2])
    (Eventually.of_forall fun n ↦ (bridgeLeftGrid_round_bounds hT n hy).1)

end HalfSpaceKPZ
