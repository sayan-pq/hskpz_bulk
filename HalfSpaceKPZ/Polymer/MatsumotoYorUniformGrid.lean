module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointRiemann
public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointFiniteLaw
public import HalfSpaceKPZ.Probability.BrownianBridgeGrid

/-! # Uniform compact grids for the midpoint shift -/

noncomputable section
public section

open Filter MeasureTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Equidistant points on the stopped interval, held at the right
endpoint beyond the last point. -/
@[expose] def matsumotoYorUniformGrid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  T*(min i (n+1):ℕ)/(n+1)

/-- The uniform grid includes the initial zero and terminal time. -/
@[simp] theorem matsumotoYorUniformGrid_zero (T : ℝ≥0) (n : ℕ) :
    matsumotoYorUniformGrid T n 0 = 0 := by simp [matsumotoYorUniformGrid]

@[simp] theorem matsumotoYorUniformGrid_end (T : ℝ≥0) (n : ℕ) :
    matsumotoYorUniformGrid T n (n+1) = T := by
  simp only [matsumotoYorUniformGrid,min_self,Nat.cast_add,Nat.cast_one]
  have h : (n:ℝ≥0)+1 ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ h]

theorem monotone_matsumotoYorUniformGrid (T : ℝ≥0) (n : ℕ) :
    Monotone (matsumotoYorUniformGrid T n) := by
  intro i j hij
  unfold matsumotoYorUniformGrid
  gcongr

theorem matsumotoYorUniformGrid_le (T : ℝ≥0) (n i : ℕ) :
    matsumotoYorUniformGrid T n i ≤ T := by
  by_cases h : i ≤ n+1
  · exact (monotone_matsumotoYorUniformGrid T n h).trans_eq (matsumotoYorUniformGrid_end T n)
  · have he : matsumotoYorUniformGrid T n i = matsumotoYorUniformGrid T n (n+1) := by
      simp only [matsumotoYorUniformGrid,min_eq_right (le_of_not_ge h),min_self]
    rw [he,matsumotoYorUniformGrid_end]

theorem strictMono_matsumotoYorUniformGrid {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    StrictMono (fun i : Fin (n+2) ↦ matsumotoYorUniformGrid T n i.val) := by
  intro i j hij
  change matsumotoYorUniformGrid T n i.val < matsumotoYorUniformGrid T n j.val
  unfold matsumotoYorUniformGrid
  rw [min_eq_left (by omega : i.val ≤ n+1),min_eq_left (by omega : j.val ≤ n+1)]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hT

@[expose] def matsumotoYorUniformMesh (T : ℝ≥0) (n : ℕ) : ℝ := (T:ℝ)/((n:ℝ)+1)

theorem matsumotoYorUniformGrid_step (T : ℝ≥0) (n : ℕ) {i : ℕ} (hi : i < n+1) :
    (matsumotoYorUniformGrid T n (i+1):ℝ)-matsumotoYorUniformGrid T n i =
      matsumotoYorUniformMesh T n := by
  simp only [matsumotoYorUniformGrid,min_eq_left (Nat.succ_le_of_lt hi), min_eq_left hi.le,
    NNReal.coe_div,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,
    matsumotoYorUniformMesh,Nat.cast_succ]
  rw [←sub_div]
  congr 1
  ring

theorem tendsto_matsumotoYorUniformMesh (T : ℝ≥0) :
    Tendsto (matsumotoYorUniformMesh T) atTop (𝓝 0) := by
  have hN := tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ ↦ (T:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)
  simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero.comp hN).const_mul (T:ℝ)

theorem matsumotoYorUniformGrid_round_eq (T : ℝ≥0) (n : ℕ) (s : ℝ≥0) :
    matsumotoYorUniformGrid T n (bridgeLeftGridIndex T n s).val =
      bridgeLeftGrid T n (bridgeLeftGridIndex T n s) := by
  unfold matsumotoYorUniformGrid bridgeLeftGrid
  rw [min_eq_left (bridgeLeftGridIndex T n s).isLt.le]

/-- The vector of the actual Brownian observations strictly after zero. -/
@[expose] def matsumotoYorUniformValues (T : ℝ≥0) (n : ℕ) (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) : ℝ :=
  p (matsumotoYorUniformGrid T n (i.val+1))

theorem measurable_matsumotoYorUniformValues (T : ℝ≥0) (n : ℕ) :
    Measurable (matsumotoYorUniformValues T n) :=
  Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _

theorem matsumotoYorMidpointExtend_uniformValues {p : C(ℝ≥0,ℝ)} (h₀ : p 0 = 0) (T : ℝ≥0)
    (n : ℕ) {i : ℕ} (hi : i ≤ n+1) :
    matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p) i = p (matsumotoYorUniformGrid T n i) := by
  cases i with
  | zero => simp [h₀]
  | succ i =>
    let j : Fin (n+1) := ⟨i,hi⟩
    rw [show i+1 = j.val+1 from rfl, matsumotoYorMidpointExtend_succ]
    rfl

theorem matsumotoYor_uniformMass_eventually_close (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) (h₀ : p 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ≤ n+1,
      |matsumotoYorMidpointMass (fun _ ↦ matsumotoYorUniformMesh T n)
        (matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p)) i -
        matsumotoYorPrimitive p (matsumotoYorUniformGrid T n i)| ≤ ε*(T:ℝ) := by
  obtain ⟨δ,hδ,hU⟩ := abs_matsumotoYorMidpointMass_sub_primitive_le p T hε
  filter_upwards [(tendsto_matsumotoYorUniformMesh T).eventually_lt_const hδ] with n hn
  intro i hi
  let a := matsumotoYorUniformGrid T n
  rw [matsumotoYorMidpointMass_congr _ _ (fun j ↦ p (a j)) (fun j hj ↦
      matsumotoYorMidpointExtend_uniformValues h₀ T n (hj.trans hi))]
  have hMass : matsumotoYorMidpointMass (fun _ ↦ matsumotoYorUniformMesh T n) (fun j ↦ p (a j)) i =
      matsumotoYorMidpointMass (fun j ↦ (a (j+1):ℝ)-a j) (fun j ↦ p (a j)) i := by
    unfold matsumotoYorMidpointMass
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change matsumotoYorUniformMesh T n * exp (p (a j)+p (a (j+1))) =
      ((matsumotoYorUniformGrid T n (j+1):ℝ)-matsumotoYorUniformGrid T n j)*exp (p (a j)+p (a (j+1)))
    rw [matsumotoYorUniformGrid_step T n ((Finset.mem_range.mp hj).trans_le hi)]
  rw [hMass]
  exact hU a i (matsumotoYorUniformGrid_zero T n) (monotone_matsumotoYorUniformGrid T n)
    (matsumotoYorUniformGrid_le T n i) (fun j hj ↦ by
      rw [matsumotoYorUniformGrid_step T n (hj.trans_le hi)]
      exact hn)

end HalfSpaceKPZ.Polymer
