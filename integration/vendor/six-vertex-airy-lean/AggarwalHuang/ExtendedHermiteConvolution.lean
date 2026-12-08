import AggarwalHuang.MehlerSemigroup
import AggarwalHuang.DeterminantDeletion

/-!
# Convolution and deletion of a site in the extended Hermite kernel

The two sides of the time ordering correspond to orthogonal spectral
ranges. Convolution is zero across opposite ranges and has the
appropriate sign within the same range.
-/

namespace AggarwalHuang

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

local notation "γ" => gaussianReal 0 1

private theorem hermiteTimeProjection_left {n : ℕ} (s u x : ℝ) :
    (fun z => hermiteTimeProjection n (s-u) x z) =
      fun z => ∑ k : Fin n, (Real.exp ((k.val:ℝ)*(s-u))*gaussianHermite k.val x) *
        gaussianHermite k.val z := rfl

private theorem hermiteTimeProjection_right {n : ℕ} (u t y : ℝ) :
    (fun z => hermiteTimeProjection n (u-t) z y) =
      fun z => ∑ k : Fin n, (Real.exp ((k.val:ℝ)*(u-t))*gaussianHermite k.val y) *
        gaussianHermite k.val z := by
  funext z
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem pair_hermiteLinear {n : ℕ} (a : Fin n → ℝ) (f : ℝ → ℝ)
    (h : ∀ k : Fin n, Integrable (fun z => gaussianHermite k.val z * f z) γ) :
    let g := fun z => (∑ k : Fin n, a k * gaussianHermite k.val z) * f z
    Integrable g γ ∧
      (∫ z, g z ∂γ) = ∑ k : Fin n, a k * (∫ z, gaussianHermite k.val z*f z ∂γ) := by
  dsimp only
  simp_rw [Finset.sum_mul,mul_assoc]
  exact ⟨integrable_finsetSum _ (fun k _ => (h k).const_mul _),by
    rw [integral_finsetSum _ (fun k _ => (h k).const_mul _)]
    simp_rw [integral_const_mul]⟩

private theorem exp_time_product (k s u t : ℝ) :
    Real.exp (k*(s-u))*Real.exp (k*(u-t)) = Real.exp (k*(s-t)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem pair_projection_projection (n : ℕ) (s u t x y : ℝ) :
    let f := fun z => hermiteTimeProjection n (s-u) x z *
      hermiteTimeProjection n (u-t) z y
    Integrable f γ ∧ (∫ z, f z ∂γ) = hermiteTimeProjection n (s-t) x y := by
  let a := fun k : Fin n => Real.exp ((k.val:ℝ)*(s-u))*gaussianHermite k.val x
  let b := fun k : Fin n => Real.exp ((k.val:ℝ)*(u-t))*gaussianHermite k.val y
  have h (k : Fin n) :
      Integrable (fun z => gaussianHermite k.val z * hermiteTimeProjection n (u-t) z y) γ ∧
      (∫ z, gaussianHermite k.val z * hermiteTimeProjection n (u-t) z y ∂γ) = b k := by
    simp_rw [fun z => congrFun (hermiteTimeProjection_right (n := n) u t y) z,
      mul_comm (gaussianHermite k.val _)]
    refine ⟨(pair_hermiteLinear b _ (fun j => integrable_gaussianHermite_mul _ _)).1,?_⟩
    rw [(pair_hermiteLinear b _ (fun j => integrable_gaussianHermite_mul _ _)).2]
    have hVal (j : Fin n) : (j.val = k.val) ↔ j = k := Fin.val_inj
    simp [integral_gaussianHermite_mul,hVal]

  simp_rw [fun z => congrFun (hermiteTimeProjection_left (n := n) s u x) z]
  refine ⟨(pair_hermiteLinear a _ (fun k => (h k).1)).1,?_⟩
  rw [(pair_hermiteLinear a _ (fun k => (h k).1)).2]
  apply Finset.sum_congr rfl
  intro k _
  rw [(h k).2]
  dsimp [a,b,hermiteTimeProjection]
  rw [← exp_time_product (k.val:ℝ) s u t]
  ring

private theorem exp_sub_abs_lt_one {s t : ℝ} (h : s < t) :
    |Real.exp (s-t)| < 1 := by
  rw [Real.abs_exp]
  exact Real.exp_lt_one_iff.mpr (sub_neg.mpr h)

private theorem pair_projection_mehler (n : ℕ) (s : ℝ) {u t : ℝ} (hut : u < t)
    (x y : ℝ) :
    let f := fun z => hermiteTimeProjection n (s-u) x z * mehlerKernel (Real.exp (u-t)) z y
    Integrable f γ ∧ (∫ z, f z ∂γ) = hermiteTimeProjection n (s-t) x y := by
  let a := fun k : Fin n => Real.exp ((k.val:ℝ)*(s-u))*gaussianHermite k.val x
  let ρ := Real.exp (u-t)
  have hρ : |ρ| < 1 := exp_sub_abs_lt_one hut
  have he (k : Fin n) :
      (fun z => gaussianHermite k.val z * mehlerKernel ρ z y) =
        fun z => mehlerKernel ρ y z * gaussianHermite k.val z := by
    funext z
    rw [mehlerKernel_symmetric hρ z y,mul_comm]
  have h (k : Fin n) := integrable_mehlerKernel_mul_hermite hρ y k.val
  simp_rw [fun z => congrFun (hermiteTimeProjection_left (n := n) s u x) z]
  refine ⟨(pair_hermiteLinear a _ (fun k => (he k).symm ▸ h k)).1,?_⟩
  rw [(pair_hermiteLinear a _ (fun k => (he k).symm ▸ h k)).2]
  apply Finset.sum_congr rfl
  intro k _
  change a k * (∫ z, gaussianHermite k.val z*mehlerKernel ρ z y ∂γ) = _
  rw [he,integral_mehlerKernel_mul_hermite hρ]
  dsimp [a,ρ,hermiteTimeProjection]
  rw [← Real.exp_nat_mul,← exp_time_product (k.val:ℝ) s u t]
  ring

private theorem pair_mehler_projection (n : ℕ) {s u : ℝ} (hsu : s < u) (t x y : ℝ) :
    let f := fun z => mehlerKernel (Real.exp (s-u)) x z *
      hermiteTimeProjection n (u-t) z y
    Integrable f γ ∧ (∫ z, f z ∂γ) = hermiteTimeProjection n (s-t) x y := by
  let b := fun k : Fin n => Real.exp ((k.val:ℝ)*(u-t))*gaussianHermite k.val y
  let ρ := Real.exp (s-u)
  have hρ : |ρ| < 1 := exp_sub_abs_lt_one hsu
  have he (k : Fin n) :
      (fun z => gaussianHermite k.val z * mehlerKernel ρ x z) =
        fun z => mehlerKernel ρ x z * gaussianHermite k.val z := by
    funext z
    rw [mul_comm]
  have h (k : Fin n) := integrable_mehlerKernel_mul_hermite hρ x k.val
  simp_rw [fun z => congrFun (hermiteTimeProjection_right (n := n) u t y) z,
    mul_comm (mehlerKernel (Real.exp (s-u)) x _)]
  refine ⟨(pair_hermiteLinear b _ (fun k => (he k).symm ▸ h k)).1,?_⟩
  rw [(pair_hermiteLinear b _ (fun k => (he k).symm ▸ h k)).2]
  apply Finset.sum_congr rfl
  intro k _
  change b k * (∫ z, gaussianHermite k.val z*mehlerKernel ρ x z ∂γ) = _
  rw [he,integral_mehlerKernel_mul_hermite hρ]
  dsimp [b,ρ,hermiteTimeProjection]
  rw [← Real.exp_nat_mul,← exp_time_product (k.val:ℝ) s u t]
  ring

/-- Convolution through an intermediate observation time. -/
theorem extendedHermiteKernel_convolution (n : ℕ) (s u t x y : ℝ) :
    let F := fun z => extendedHermiteKernel n s x u z * extendedHermiteKernel n u z t y
    Integrable F γ ∧
    (∫ z, F z ∂γ) = ((if u ≤ s then (1:ℝ) else 0)-(if u<t then 1 else 0)) *
      extendedHermiteKernel n s x t y := by
  have hA := pair_projection_projection n s u t x y
  by_cases hsu : s < u <;> by_cases hut : u < t
  · have hB := pair_projection_mehler n s hut x y
    have hC := pair_mehler_projection n hsu t x y
    have hD : Integrable (fun z => mehlerKernel (Real.exp (s-u)) x z *
        mehlerKernel (Real.exp (u-t)) z y) γ :=
      integrable_mehlerKernel_mul_mehlerKernel (exp_sub_abs_lt_one hsu)
        (exp_sub_abs_lt_one hut) (Real.exp_pos _) x y
    have hDE := integral_mehlerKernel_mul_mehlerKernel (exp_sub_abs_lt_one hsu)
      (exp_sub_abs_lt_one hut) (Real.exp_pos _) x y
    rw [← Real.exp_add,show s-u+(u-t)=s-t by ring] at hDE
    simp only [extendedHermiteKernel,hsu,hut,hsu.trans hut,not_le_of_gt hsu,if_true,if_false]
    simp_rw [sub_mul,mul_sub]
    refine ⟨((hA.1.sub hB.1).sub (hC.1.sub hD)),?_⟩
    have hBoth := integral_sub (hA.1.sub hB.1) (hC.1.sub hD)
    simp only [Pi.sub_apply] at hBoth
    rw [hBoth,integral_sub hA.1 hB.1,
      integral_sub hC.1 hD,hA.2,hB.2,hC.2,hDE]
    ring
  · have hC := pair_mehler_projection n hsu t x y
    simp only [extendedHermiteKernel,hsu,hut,not_le_of_gt hsu,if_true,if_false,sub_zero,zero_mul]
    simp_rw [sub_mul]
    exact ⟨hA.1.sub hC.1,by rw [integral_sub hA.1 hC.1,hA.2,hC.2,sub_self]⟩
  · have hB := pair_projection_mehler n s hut x y
    simp only [extendedHermiteKernel,hsu,hut,le_of_not_gt hsu,if_true,if_false,sub_zero,sub_self,zero_mul]
    simp_rw [mul_sub]
    exact ⟨hA.1.sub hB.1,by rw [integral_sub hA.1 hB.1,hA.2,hB.2,sub_self]⟩
  · have hst : ¬s<t := not_lt_of_ge ((le_of_not_gt hut).trans (le_of_not_gt hsu))
    simpa only [extendedHermiteKernel,hsu,hut,hst,le_of_not_gt hsu,if_true,if_false,
      sub_zero,one_mul] using hA

private theorem extendedHermiteKernel_trace (n : ℕ) (u : ℝ) :
    Integrable (fun z => extendedHermiteKernel n u z u z) γ ∧
      (∫ z, extendedHermiteKernel n u z u z ∂γ) = n := by
  simp only [extendedHermiteKernel_sameTime,gaussianHermiteKernel]
  refine ⟨integrable_finsetSum _ (fun k _ => integrable_gaussianHermite_mul _ _),?_⟩
  rw [integral_finsetSum _ (fun k _ => integrable_gaussianHermite_mul _ _)]
  simp [integral_gaussianHermite_mul]

/-- The determinant with one extra vertex at time `u` integrates to
the determinant of the retained vertices times the number of vacancies
at time `u`. -/
theorem extendedHermiteKernel_delete {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (s x : ι → ℝ) (u : ℝ) :
    let A := Matrix.of fun i j => extendedHermiteKernel n (s i) (x i) (s j) (x j)
    let v := Sum.elim s (fun (_ : PUnit.{1}) => u)
    let y := fun z : ℝ => Sum.elim x (fun (_ : PUnit.{1}) => z)
    let D := fun z => (Matrix.of fun i j =>
      extendedHermiteKernel n (v i) (y z i) (v j) (y z j)).det
    Integrable D γ ∧ (∫ z, D z ∂γ) =
      ((n:ℝ)-((Finset.univ.filter fun i => s i = u).card:ℝ))*A.det := by
  dsimp only
  let A := Matrix.of fun i j => extendedHermiteKernel n (s i) (x i) (s j) (x j)
  let a : ι → ℝ := fun i => if u ≤ s i then 1 else 0
  let b : ι → ℝ := fun i => if u < s i then 1 else 0
  have h (z : ℝ) :
      (Matrix.of fun i j => extendedHermiteKernel n
        (Sum.elim s (fun (_ : PUnit.{1}) => u) i) (Sum.elim x (fun (_ : PUnit.{1}) => z) i)
        (Sum.elim s (fun (_ : PUnit.{1}) => u) j) (Sum.elim x (fun (_ : PUnit.{1}) => z) j)) =
      fromBlocks A (replicateCol PUnit.{1} (fun i => extendedHermiteKernel n (s i) (x i) u z))
        (replicateRow PUnit.{1} (fun j => extendedHermiteKernel n u z (s j) (x j)))
        (Matrix.of fun (_ _ : PUnit.{1}) => extendedHermiteKernel n u z u z) := by
    ext (i|i) (j|j) <;> rfl
  refine ⟨?_,?_⟩
  · have hFn := funext fun z => congrArg Matrix.det (h z)
    rw [hFn]
    exact integrable_det_border_of_kernel_products γ A _ _ _ (extendedHermiteKernel_trace n u).1
      (fun i j => (extendedHermiteKernel_convolution n (s i) u (s j) (x i) (x j)).1)
  have hInt := integral_congr_ae (μ := γ) (ae_of_all γ fun z => congrArg Matrix.det (h z))
  rw [hInt]
  rw [integral_det_border_of_kernel_composition γ A _ _ _ a b (extendedHermiteKernel_trace n u).1
    (fun i j => (extendedHermiteKernel_convolution n (s i) u (s j) (x i) (x j)).1)
    (fun i j => (extendedHermiteKernel_convolution n (s i) u (s j) (x i) (x j)).2),
    (extendedHermiteKernel_trace n u).2]
  have hCount (i : ι) : a i-b i = if s i = u then 1 else 0 := by
    rcases lt_trichotomy (s i) u with h|h|h
    · simp [a,b,h.ne,not_le_of_gt h,not_lt_of_ge h.le]
    · simp [a,b,h]
    · simp [a,b,h.ne',h,h.le]
  rw [← Finset.sum_sub_distrib]
  simp [hCount,A]

/-- Formula for the integral after deleting a single site. -/
theorem integral_extendedHermiteKernel_delete {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (s x : ι → ℝ) (u : ℝ) :
    let A := Matrix.of fun i j => extendedHermiteKernel n (s i) (x i) (s j) (x j)
    let v := Sum.elim s (fun (_ : PUnit.{1}) => u)
    let y := fun z : ℝ => Sum.elim x (fun (_ : PUnit.{1}) => z)
    (∫ z, (Matrix.of fun i j => extendedHermiteKernel n (v i) (y z i) (v j) (y z j)).det ∂γ) =
      ((n:ℝ)-((Finset.univ.filter fun i => s i = u).card:ℝ))*A.det :=
  (extendedHermiteKernel_delete n s x u).2

end

end AggarwalHuang
