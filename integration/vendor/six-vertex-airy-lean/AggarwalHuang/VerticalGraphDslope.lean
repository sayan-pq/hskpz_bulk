import AggarwalHuang.VerticalGraphDoublePole

/-!
# Decay of the entire remainder after removing a second-order pole
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem VerticalGraph.tendsto_second_dslope_integral_sub_zero (γ : VerticalGraph)
    {B : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℝ) (z : ℂ)
    {g : ℝ → ℝ} (hNeg : Tendsto g atBot (𝓝 0)) (hPos : Tendsto g atTop (𝓝 0))
    (hBound : ∀ u ∈ Icc (-(max B |c|)) (max B |c|), ∀ a : ℝ,
      ‖f (verticalLinePoint u a)‖ ≤ g a) :
    let H := dslope (dslope f z) z
    Tendsto (fun n : ℕ =>
      (∫ a in z.im-(n:ℝ)..z.im+(n:ℝ), γ.velocity a*H (γ.path a))-
        I*(∫ a in z.im-(n:ℝ)..z.im+(n:ℝ), H (verticalLinePoint c a))) atTop (𝓝 0) := by
  intro H
  have hH : Differentiable ℂ H :=
    differentiable_dslope_entire (differentiable_dslope_entire hf z) z
  have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hCap (q : ℕ → ℝ) (hq : ∀ n, |q n-z.im| = (n:ℝ))
      (hLim : Tendsto (fun n => g (q n)) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ u in (γ.path (q n)).re..c, H (verticalLinePoint u (q n)))
        atTop (𝓝 0) := by
    let M (n : ℕ) := g (q n)+‖deriv f z‖*(n:ℝ)⁻¹+‖f z‖*((n:ℝ)⁻¹)^2
    have hM : Tendsto M atTop (𝓝 0) := by
      simpa only [M,mul_zero,zero_add,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        (hLim.add (hInv.const_mul ‖deriv f z‖)).add ((hInv.pow 2).const_mul ‖f z‖)
    apply squeeze_zero_norm' (a := fun n => (B+|c|)*M n) ?_
      (by simpa only [mul_zero] using hM.const_mul (B+|c|))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    apply γ.norm_horizontal_cap_le hB c (q n)
    intro u hu
    simpa only [hq n,M,H] using norm_second_dslope_strip_le z u (q n) (g (q n))
      (by rw [hq n]; exact hN) (hBound u hu (q n))
  have hLow := hCap (fun n => z.im-(n:ℝ))
    (fun n => by rw [show z.im-(n:ℝ)-z.im = -(n:ℝ) by ring,abs_neg,
                       abs_of_nonneg (Nat.cast_nonneg n)])
    (hNeg.comp (tendsto_vertical_coord_neg z.im))
  have hHigh := hCap (fun n => z.im+(n:ℝ))
    (fun n => by rw [show z.im+(n:ℝ)-z.im = (n:ℝ) by ring,abs_of_nonneg (Nat.cast_nonneg n)])
    (hPos.comp (tendsto_vertical_coord_pos z.im))
  have h := hLow.sub hHigh
  simpa only [sub_self] using h.congr (fun n =>
    (γ.integral_entire_sub_eq_caps hH (by linarith only [Nat.cast_nonneg (α := ℝ) n]) c).symm)

theorem VerticalGraph.integral_doublePole_decomposition (γ : VerticalGraph)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) {lo hi : ℝ} (hab : lo ≤ hi) :
    (∫ a in lo..hi, γ.velocity a*(f (γ.path a)/(γ.path a-z)^2)) =
      (∫ a in lo..hi, γ.velocity a*dslope (dslope f z) z (γ.path a))+
        deriv f z*(∫ a in lo..hi, γ.velocity a*(γ.path a-z)⁻¹)+
        f z*(∫ a in lo..hi, γ.velocity a*((γ.path a-z)^2)⁻¹) := by
  let H := dslope (dslope f z) z
  have hH : Differentiable ℂ H :=
    differentiable_dslope_entire (differentiable_dslope_entire hf z) z
  have hI (g : ℂ → ℂ) (hg : ContinuousOn g ((γ.arc lo hi).path '' Icc lo hi)) :
      IntervalIntegrable (fun a => γ.velocity a*g (γ.path a)) volume lo hi :=
    (γ.arc lo hi).intervalIntegrable_integrand hab hg
  have hP : ContinuousOn (fun w : ℂ => (w-z)⁻¹) (γ.path '' Icc lo hi) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (by
      rintro w ⟨a,ha,rfl⟩
      exact sub_ne_zero.mpr (γ.path_ne hz a))
  have hQ : ContinuousOn (fun w : ℂ => ((w-z)^2)⁻¹) (γ.path '' Icc lo hi) :=
    ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ (by
      rintro w ⟨a,ha,rfl⟩
      exact pow_ne_zero 2 (sub_ne_zero.mpr (γ.path_ne hz a)))
  have hPoint (a : ℝ) : γ.velocity a*(f (γ.path a)/(γ.path a-z)^2) =
      γ.velocity a*H (γ.path a)+deriv f z*(γ.velocity a*(γ.path a-z)⁻¹)+
        f z*(γ.velocity a*((γ.path a-z)^2)⁻¹) := by
    rw [second_dslope_decomposition f z (γ.path a) (γ.path_ne hz a)]
    dsimp only [H]
    ring
  simp_rw [hPoint]
  rw [intervalIntegral.integral_add ((hI H hH.continuous.continuousOn).add
      ((hI _ hP).const_mul (deriv f z))) ((hI _ hQ).const_mul (f z)),
    intervalIntegral.integral_add (hI H hH.continuous.continuousOn)
      ((hI _ hP).const_mul (deriv f z)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

end

end AggarwalHuang
