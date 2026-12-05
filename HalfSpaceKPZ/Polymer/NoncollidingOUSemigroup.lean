module

public import HalfSpaceKPZ.Polymer.HermiteOUFinitePathLaw

/-! # Chapman–Kolmogorov for the noncolliding OU density -/

noncomputable section

public section

open Filter MeasureTheory Matrix Set Real
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem integrable_ornsteinUhlenbeckKernel_mul_two {r s : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < s) (hs₁ : s < 1) (x y : ℝ) :
    Integrable (fun z ↦ ornsteinUhlenbeckKernel r x z * ornsteinUhlenbeckKernel s z y) := by
  let v : ℝ≥0 := (1-s^2).toNNReal
  let C := (√(2*Real.pi*v))⁻¹
  have hC : 0 ≤ C := by positivity
  have hV : 0 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁.le) (show 0 ≤ 1+s by positivity)]
  have cR : Continuous (fun z ↦ ornsteinUhlenbeckKernel r x z) := by
    unfold ornsteinUhlenbeckKernel
    fun_prop
  have cS : Continuous (fun z ↦ ornsteinUhlenbeckKernel s z y) := by
    unfold ornsteinUhlenbeckKernel
    fun_prop
  have hI : Integrable (fun z ↦ ornsteinUhlenbeckKernel r x z) := by
    simpa only [pow_zero,mul_one] using integrable_ornsteinUhlenbeckKernel_mul_pow hr hr₁ x 0
  refine (hI.const_mul C).mono' (cR.mul cS).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hBound : ornsteinUhlenbeckKernel s z y ≤ C := by
    change heatKernel v (y-s*z) ≤ _
    rw [heatKernel_apply]
    exact mul_le_of_le_one_right hC (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hNon {c x y : ℝ} : 0 ≤ ornsteinUhlenbeckKernel c x y := heatKernel_nonneg _ _
  rw [Real.norm_of_nonneg (mul_nonneg hNon hNon)]
  exact (mul_le_mul_of_nonneg_left hBound hNon).trans_eq (mul_comm _ _)

private theorem det_ouKernel_mul_integral {n : ℕ} {r s : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < s) (hs₁ : s < 1) (x y : Fin n → ℝ) :
    (∫ z : Fin n → ℝ, (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (z j)).det *
      (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel s (z i) (y j)).det ∂(Measure.pi fun _ ↦ volume)) =
      (n.factorial:ℝ)*(Matrix.of fun i j ↦ ornsteinUhlenbeckKernel (r*s) (x i) (y j)).det := by
  let F (i : Fin n) (z : ℝ) := ornsteinUhlenbeckKernel r (x i) z
  let G (j : Fin n) (z : ℝ) := ornsteinUhlenbeckKernel s z (y j)
  have hI (i j : Fin n) : Integrable (fun z ↦ F i z * G j z) :=
    integrable_ornsteinUhlenbeckKernel_mul_two hr hr₁ hs hs₁ (x i) (y j)
  have hMat : (Matrix.of fun i j ↦ (∫ z, G i z*F j z)) =
      (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel (r*s) (x i) (y j))ᵀ := by
    ext i j
    simp only [Matrix.of_apply,Matrix.transpose_apply,F,G]
    simp_rw [mul_comm (ornsteinUhlenbeckKernel s _ _)]
    exact integral_ornsteinUhlenbeckKernel_mul hr.le hr₁ hs hs₁ _ _
  have he (z : Fin n → ℝ) : (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel s (z i) (y j)).det =
      (Matrix.of fun i j ↦ G i (z j)).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [he]
  rw [show (∫ z : Fin n → ℝ, (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (z j)).det *
      (Matrix.of fun i j ↦ G i (z j)).det ∂(Measure.pi fun _ ↦ volume)) =
      (n.factorial:ℝ)*(Matrix.of fun i j ↦ (∫ z, G i z*F j z)).det by
    simpa only [Fintype.card_fin] using integral_det_mul_det_pi volume F G hI,
    hMat,Matrix.det_transpose]

/-- The noncolliding OU transition composes by multiplying the correlations. -/
theorem integral_noncollidingOUTransitionDensity_mul {n : ℕ} {r s : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < s) (hs₁ : s < 1) (x y : Fin n → ℝ) :
    (∫ z, noncollidingOUTransitionDensity r x z * noncollidingOUTransitionDensity s z y
      ∂(Measure.pi fun _ ↦ volume)) = noncollidingOUTransitionDensity (r*s) x y := by
  let V (z : Fin n → ℝ) := (Matrix.vandermonde z).det
  let D (c : ℝ) (x y : Fin n → ℝ) := (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel c (x i) (y j)).det
  let R (c : ℝ) := ∏ j : Fin n, c^j.val
  have hR : R (r*s) = R r * R s := by simp [R,mul_pow,Finset.prod_mul_distrib]
  have hNr : 0 < R r := Finset.prod_pos fun _ _ ↦ pow_pos hr _
  have hNs : 0 < R s := Finset.prod_pos fun _ _ ↦ pow_pos hs _
  have hn : (0:ℝ) < n.factorial := by positivity
  by_cases hx : Function.Injective x
  · have hX : V x ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
    let C := (V x*V y)/((n.factorial:ℝ)^2*(V x)^2*(R r*R s))
    have hFact (z : Fin n → ℝ) :
        noncollidingOUTransitionDensity r x z * noncollidingOUTransitionDensity s z y =
          C*(D r x z*D s z y) := by
      by_cases hz : Function.Injective z
      · have hZ : V z ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hz
        unfold noncollidingOUTransitionDensity
        change (D r x z*V z*V x / ((n.factorial:ℝ)*((V x)^2*R r))) *
          (D s z y*V y*V z / ((n.factorial:ℝ)*((V z)^2*R s))) = _
        dsimp only [C]
        field_simp
      · have hV : V z = 0 := not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hz)
        obtain ⟨i,j,hij,hne⟩ := Matrix.det_vandermonde_eq_zero_iff.mp hV
        have hD : D s z y = 0 := by
          apply Matrix.det_zero_of_row_eq hne
          funext k
          simp only [Matrix.of_apply,hij]
        simp [noncollidingOUTransitionDensity,show (Matrix.vandermonde z).det = 0 from hV,hD]
    simp_rw [hFact, integral_const_mul]
    change C*(∫ z : Fin n → ℝ, (D r x z*D s z y) ∂(Measure.pi fun _ ↦ volume)) = _
    rw [show (∫ z : Fin n → ℝ, (D r x z*D s z y) ∂(Measure.pi fun _ ↦ volume)) =
      (n.factorial:ℝ)*D (r*s) x y from det_ouKernel_mul_integral hr hr₁ hs hs₁ x y]
    unfold noncollidingOUTransitionDensity
    change C*((n.factorial:ℝ)*D (r*s) x y) = D (r*s) x y*V y*V x/((n.factorial:ℝ)*((V x)^2*R (r*s)))
    rw [hR]
    dsimp only [C]
    field_simp
  · have hV : (Matrix.vandermonde x).det = 0 := not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hx)
    simp [noncollidingOUTransitionDensity,hV]

end HalfSpaceKPZ.Polymer
