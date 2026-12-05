module

public import HalfSpaceKPZ.Polymer.VerticalCauchyProjection
public import HalfSpaceKPZ.Polymer.ACQSaddleSineResidues

/-! # Cancellation of the integrated first sine residue on the negative line -/

public section

open Filter MeasureTheory Finset
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A product of two Cauchy resolvents times a bounded holomorphic factor
has zero integral on a vertical line left of both resolvent poles. -/
theorem integral_vertical_resolvents_mul_eq_zero {g : ℂ → ℂ} {a C : ℝ}
    (hC : 0 ≤ C) (hg : DifferentiableOn ℂ g {z | z.re ≤ a})
    (hBound : ∀ z : ℂ, z.re ≤ a → ‖g z‖ ≤ C)
    (p q : ℝ) (hp : a < p) (hq : a < q) :
    (∫ y : ℝ, g ((a:ℂ)+(y:ℂ)*Complex.I) *
      ((((a:ℂ)+(y:ℂ)*Complex.I)-(p:ℂ))⁻¹ *
        (((a:ℂ)+(y:ℂ)*Complex.I)-(q:ℂ))⁻¹)) = 0 := by
  let f (z : ℂ) := g z * ((z-(p:ℂ))⁻¹*(z-(q:ℂ))⁻¹)
  let δ := min (p-a) (q-a)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hp) (sub_pos.mpr hq)
  let B (y : ℝ) := C*(δ^2+y^2)⁻¹
  have hBI : Integrable B := ((integrable_inv_sq_shift hδ 0).const_mul C).congr
    (ae_of_all _ fun y ↦ by simp only [B,sub_zero])
  have hD : DifferentiableOn ℂ f {z | z.re ≤ a} := by
    intro z hz
    have hn (r : ℝ) (hr : a < r) : z-(r:ℂ) ≠ 0 := by
      intro e
      have he := congrArg Complex.re (sub_eq_zero.mp e)
      simp only [Complex.ofReal_re] at he
      exact hr.not_ge (he ▸ hz)
    have hP : DifferentiableAt ℂ (fun z : ℂ ↦ (z-(p:ℂ))⁻¹) z :=
      (differentiableAt_id.sub_const _).inv (hn p hp)
    have hQ : DifferentiableAt ℂ (fun z : ℂ ↦ (z-(q:ℂ))⁻¹) z :=
      (differentiableAt_id.sub_const _).inv (hn q hq)
    exact (hg z hz).mul (hP.mul hQ).differentiableWithinAt
  have hDistance (r x y : ℝ) (hx : x ≤ a) (hr : δ ≤ r-a) :
      δ^2+y^2 ≤ ‖(x:ℂ)+(y:ℂ)*Complex.I-(r:ℂ)‖^2 := by
    rw [norm_vertical_sub]
    simp only [Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    nlinarith only [sq_nonneg (r-x-δ),mul_nonneg hδ.le (show 0 ≤ r-x-δ by linarith)]
  have hDom (x : ℝ) (hx : x ≤ a) (y : ℝ) : ‖f ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ B y := by
    let z : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
    have hz : z.re ≤ a := by simpa [z,Complex.add_re,Complex.mul_re] using hx
    have hA := hDistance p x y hx (min_le_left _ _)
    have hB' := hDistance q x y hx (min_le_right _ _)
    have hInv (r : ℝ) (hr : δ^2+y^2 ≤ ‖z-(r:ℂ)‖^2) :
        ‖(z-(r:ℂ))⁻¹‖^2 ≤ (δ^2+y^2)⁻¹ := by
      rw [norm_inv,inv_pow]
      exact inv_anti₀ (by positivity) hr
    have hProd : ‖(z-(p:ℂ))⁻¹‖*‖(z-(q:ℂ))⁻¹‖ ≤ (δ^2+y^2)⁻¹ := by
      nlinarith only [sq_nonneg (‖(z-(p:ℂ))⁻¹‖-‖(z-(q:ℂ))⁻¹‖),hInv p hA,hInv q hB']
    unfold f B
    simp only [norm_mul]
    exact mul_le_mul (hBound z hz) hProd (by positivity) hC
  have hBEnd {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ (s n)^2) atTop atTop) :
      Tendsto (B ∘ s) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (δ^2) hs)
    change Tendsto (fun n ↦ C*(δ^2+(s n)^2)⁻¹) atTop (𝓝 0)
    simpa only [Function.comp_apply,mul_zero] using h.const_mul C
  have hPos : Tendsto (fun n : ℕ ↦ ((n:ℝ))^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hNeg : Tendsto (fun n : ℕ ↦ (-(n:ℝ))^2) atTop atTop := by simpa only [neg_sq] using hPos
  have hEnd (y : ℝ) : Tendsto (fun n : ℕ ↦ f (((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*Complex.I)) atTop (𝓝 0) := by
    let z (n : ℕ) : ℂ := ((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*Complex.I
    have hz (n : ℕ) : (z n).re ≤ a := by simp [z,Complex.add_re,Complex.mul_re]
    have hInv (r : ℝ) (hr : a < r) (n : ℕ) :
        ‖(z n-(r:ℂ))⁻¹‖ ≤ (r-a+(n:ℝ))⁻¹ := by
      rw [norm_inv]
      have hh := Complex.abs_re_le_norm (z n-(r:ℂ))
      simp only [z,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero] at hh
      refine inv_anti₀ (by positivity) ?_
      exact (show r-a+(n:ℝ) = -(a-(n:ℝ)-r) by ring).le.trans ((neg_le_abs _).trans hh)
    have hZero (r : ℝ) : Tendsto (fun n : ℕ ↦ (r-a+(n:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (r-a) tendsto_natCast_atTop_atTop)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun n : ℕ ↦ C*((p-a+(n:ℝ))⁻¹*(q-a+(n:ℝ))⁻¹))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · change ‖f (z n)‖ ≤ C*((p-a+(n:ℝ))⁻¹*(q-a+(n:ℝ))⁻¹)
      simp only [f,norm_mul]
      exact mul_le_mul (hBound _ (hz n)) (mul_le_mul (hInv p hp n) (hInv q hq n)
        (norm_nonneg _) (by positivity)) (by positivity) hC
    · simpa only [mul_zero] using ((hZero p).mul (hZero q)).const_mul C
  exact verticalIntegral_eq_zero_of_left_envelope hD hBI hDom (hBEnd hNeg) (hBEnd hPos) hEnd

end HalfSpaceKPZ.Polymer
