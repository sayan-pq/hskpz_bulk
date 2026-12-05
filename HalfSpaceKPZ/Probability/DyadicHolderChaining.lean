module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Deterministic dyadic chaining on a compact interval -/

noncomputable section

public section

open Filter Set Real
open scoped Topology

namespace HalfSpaceKPZ

/-- The dyadic node with integer index `k` on grid `n`. -/
@[expose] def dyadicGridPoint (n : ℕ) (k : ℤ) : ℝ := (k:ℝ) / 2^n

theorem dyadicGridPoint_mem_unitInterval (n : ℕ) {k : ℤ}
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ ((2^n:ℕ):ℤ)) : dyadicGridPoint n k ∈ Icc (0:ℝ) 1 := by
  unfold dyadicGridPoint
  refine ⟨div_nonneg (by exact_mod_cast hk₀) (by positivity),?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
  rw [one_mul]
  exact_mod_cast hk₁

theorem dist_dyadicGridPoint_succ (n : ℕ) (k : ℤ) :
    dist (dyadicGridPoint n (k+1)) (dyadicGridPoint n k) = (1/2:ℝ)^n := by
  rw [Real.dist_eq,dyadicGridPoint,dyadicGridPoint,Int.cast_add,Int.cast_one,← sub_div,
    add_sub_cancel_left,abs_of_nonneg (by positivity),div_pow,one_pow]

private def dyadicFloorIndex (n : ℕ) (t : ℝ) : ℤ := ⌊t*2^n⌋

private def dyadicFloorPoint (n : ℕ) (t : ℝ) : ℝ := dyadicGridPoint n (dyadicFloorIndex n t)

private theorem dyadicFloorIndex_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ dyadicFloorIndex n t := Int.floor_nonneg.mpr (by positivity)

private theorem dyadicFloorIndex_le (n : ℕ) {t : ℝ} (ht : t ≤ 1) :
    dyadicFloorIndex n t ≤ ((2^n:ℕ):ℤ) := by
  have h : dyadicFloorIndex n t < ((2^n:ℕ):ℤ)+1 := by
    apply Int.floor_lt.mpr
    push_cast
    have hM := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^n)
    linarith only [hM]
  omega

private theorem dist_dyadicFloorPoint_le (n : ℕ) (t : ℝ) :
    dist (dyadicFloorPoint n t) t ≤ (1/2:ℝ)^n := by
  have h₀ := Int.floor_le (t*(2:ℝ)^n)
  have h₁ := Int.lt_floor_add_one (t*(2:ℝ)^n)
  have hpos : (0:ℝ) < 2^n := by positivity
  unfold dyadicFloorPoint dyadicGridPoint dyadicFloorIndex
  rw [Real.dist_eq,div_pow,one_pow,div_sub' hpos.ne',abs_div,abs_of_pos hpos,
    div_le_div_iff_of_pos_right hpos,mul_comm ((2:ℝ)^n) t]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem tendsto_dyadicFloorPoint (t : ℝ) :
    Tendsto (fun n ↦ dyadicFloorPoint n t) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_dyadicFloorPoint_le n t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

private theorem dyadicFloorIndex_succ (n : ℕ) (t : ℝ) :
    dyadicFloorIndex (n+1) t = 2*dyadicFloorIndex n t ∨
      dyadicFloorIndex (n+1) t = 2*dyadicFloorIndex n t+1 := by
  let x := t*(2:ℝ)^n
  have he : t*(2:ℝ)^(n+1) = 2*x := by unfold x; rw [pow_succ]; ring
  have hl : 2*⌊x⌋ ≤ ⌊2*x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith only [Int.floor_le x]
  have hu : ⌊2*x⌋ < 2*⌊x⌋+2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith only [Int.lt_floor_add_one x]
  unfold dyadicFloorIndex
  rw [he]
  change ⌊2*x⌋ = 2*⌊x⌋ ∨ ⌊2*x⌋ = 2*⌊x⌋+1
  omega

private theorem dyadicGridPoint_double (n : ℕ) (k : ℤ) :
    dyadicGridPoint (n+1) (2*k) = dyadicGridPoint n k := by
  unfold dyadicGridPoint
  push_cast
  rw [pow_succ]
  field_simp

private theorem dyadicFloorIndex_close (n : ℕ) {s t : ℝ} (hst : s ≤ t)
    (hd : t-s ≤ (1/2:ℝ)^n) :
    dyadicFloorIndex n t = dyadicFloorIndex n s ∨
      dyadicFloorIndex n t = dyadicFloorIndex n s+1 := by
  let x := s*(2:ℝ)^n
  let y := t*(2:ℝ)^n
  have hpos : (0:ℝ) < 2^n := by positivity
  have hxy : x ≤ y := mul_le_mul_of_nonneg_right hst hpos.le
  have hClose : y-x ≤ 1 := by
    rw [div_pow,one_pow,(le_div_iff₀ hpos)] at hd
    unfold x y
    rw [← sub_mul]
    exact hd
  have hl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  have hu : ⌊y⌋ < ⌊x⌋+2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith only [hClose,Int.lt_floor_add_one x]
  change ⌊y⌋ = ⌊x⌋ ∨ ⌊y⌋ = ⌊x⌋+1
  omega

private theorem exists_dyadic_scale {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ n : ℕ, (1/2:ℝ)^(n+1) < d ∧ d ≤ (1/2:ℝ)^n := by
  have h : ∃ m : ℕ, (1/2:ℝ)^m < d :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const hd).exists
  let m := Nat.find h
  have hm : (1/2:ℝ)^m < d := Nat.find_spec h
  cases hm₀ : m with
  | zero =>
      rw [hm₀,pow_zero] at hm
      exact False.elim ((not_lt_of_ge hd₁) hm)
  | succ n =>
      refine ⟨n,hm₀ ▸ hm,le_of_not_gt (Nat.find_min h ?_)⟩
      change n < m
      omega

/-- Uniform bounds on neighboring dyadic increments give a bound for every
pair in the interval by chaining to their dyadic approximants. -/
theorem dyadic_holder_bound_of_continuous (f : ℝ → ℝ) (hf : Continuous f) {A α r : ℝ}
    (hA : 0 ≤ A) (hα : 0 < α) (hr : 0 < r) (hr₁ : r < 1) (hrα : r ≤ (1/2:ℝ)^α)
    (hEdge : ∀ (n : ℕ) (k : ℤ), 0 ≤ k → k < ((2^n:ℕ):ℤ) →
      dist (f (dyadicGridPoint n (k+1))) (f (dyadicGridPoint n k)) ≤ A*r^n) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (f s) (f t) ≤ ((A+2*(A*r)/(1-r))*(2:ℝ)^α)*dist s t^α := by
  have hApprox (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
      dist (f (dyadicFloorPoint n t)) (f t) ≤ (A*r)*r^n/(1-r) := by
    apply dist_le_of_le_geometric_of_tendsto r (A*r) hr₁ ?_
      ((hf.continuousAt (x := t)).tendsto.comp (tendsto_dyadicFloorPoint t)) n
    intro j
    let k := dyadicFloorIndex j t
    rcases dyadicFloorIndex_succ j t with h | h
    · change dist (f (dyadicGridPoint j k)) (f (dyadicGridPoint (j+1) (dyadicFloorIndex (j+1) t))) ≤ _
      rw [h,dyadicGridPoint_double,dist_self]
      positivity
    · have hk₀ : 0 ≤ k := dyadicFloorIndex_nonneg j ht.1
      have hk₁ : 2*k < ((2^(j+1):ℕ):ℤ) := by
        have hUpper := dyadicFloorIndex_le (j+1) ht.2
        rw [h] at hUpper
        change 2*k+1 ≤ _ at hUpper
        omega
      have he := hEdge (j+1) (2*k) (by omega) hk₁
      change dist (f (dyadicGridPoint j k)) (f (dyadicGridPoint (j+1) (dyadicFloorIndex (j+1) t))) ≤ _
      rw [h,← dyadicGridPoint_double j k,dist_comm]
      exact he.trans_eq (by rw [pow_succ]; ring)
  let K₀ := A+2*(A*r)/(1-r)
  have hK₀ : 0 ≤ K₀ := by unfold K₀; positivity
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t with hSymm
  · rw [dist_comm s t,dist_comm (f s)]
    exact hSymm t ht s hs (le_of_not_ge hst)
  rcases hst.eq_or_lt with e | hst
  · rw [e,dist_self,dist_self,Real.zero_rpow hα.ne',mul_zero]
  have hp : 0 < dist s t := dist_pos.mpr hst.ne
  have hD : dist s t = t-s := by rw [dist_comm,Real.dist_eq,abs_of_nonneg (by linarith)]
  have hD₁ : dist s t ≤ 1 := by rw [hD]; linarith only [hs.1,ht.2]
  obtain ⟨n,hn₀,hn₁⟩ := exists_dyadic_scale hp hD₁
  have hNodes : dist (f (dyadicFloorPoint n s)) (f (dyadicFloorPoint n t)) ≤ A*r^n := by
    let k := dyadicFloorIndex n s
    rcases dyadicFloorIndex_close n hst.le (hD ▸ hn₁) with h | h
    · unfold dyadicFloorPoint
      rw [h,dist_self]
      positivity
    · have hk₀ := dyadicFloorIndex_nonneg n hs.1
      have hk₁ : k < ((2^n:ℕ):ℤ) := by
        have hUpper := dyadicFloorIndex_le n ht.2
        rw [h] at hUpper
        change k+1 ≤ _ at hUpper
        omega
      unfold dyadicFloorPoint
      rw [h,dist_comm]
      exact hEdge n k hk₀ hk₁
  have hChained : dist (f s) (f t) ≤ K₀*r^n := by
    calc
      _ ≤ dist (f s) (f (dyadicFloorPoint n s)) +
          (dist (f (dyadicFloorPoint n s)) (f (dyadicFloorPoint n t)) +
            dist (f (dyadicFloorPoint n t)) (f t)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ ≤ (A*r)*r^n/(1-r) + (A*r^n + (A*r)*r^n/(1-r)) := by
        rw [dist_comm (f s)]
        exact add_le_add (hApprox s hs n) (add_le_add hNodes (hApprox t ht n))
      _ = K₀*r^n := by unfold K₀; ring
  have hn : (1/2:ℝ)^n ≤ 2*dist s t := by rw [pow_succ] at hn₀; linarith only [hn₀]
  have hR : r^n ≤ ((1/2:ℝ)^n)^α := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    exact pow_le_pow_left₀ hr.le hrα n
  have hDα := Real.rpow_le_rpow (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n) hn hα.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) dist_nonneg] at hDα
  exact hChained.trans <| (mul_le_mul_of_nonneg_left (hR.trans hDα) hK₀).trans_eq (by ring)

theorem dyadic_holder_of_continuous (f : ℝ → ℝ) (hf : Continuous f) {A α r : ℝ}
    (hA : 0 ≤ A) (hα : 0 < α) (hr : 0 < r) (hr₁ : r < 1) (hrα : r ≤ (1/2:ℝ)^α)
    (hEdge : ∀ (n : ℕ) (k : ℤ), 0 ≤ k → k < ((2^n:ℕ):ℤ) →
      dist (f (dyadicGridPoint n (k+1))) (f (dyadicGridPoint n k)) ≤ A*r^n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (f s) (f t) ≤ K*dist s t^α :=
  ⟨_,by positivity,dyadic_holder_bound_of_continuous f hf hA hα hr hr₁ hrα hEdge⟩

end HalfSpaceKPZ
