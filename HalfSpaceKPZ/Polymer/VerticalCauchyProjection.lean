module

public import HalfSpaceKPZ.Polymer.VerticalContourShift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Vertical Cauchy integrals of rational principal parts -/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace HalfSpaceKPZ.Polymer

theorem verticalIntegral_eq_zero_of_left_envelope {f : ℂ → ℂ} {a : ℝ}
    (hD : DifferentiableOn ℂ f {z | z.re ≤ a}) {B : ℝ → ℝ} (hB : Integrable B)
    (hBound : ∀ x ≤ a, ∀ y : ℝ, ‖f ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ B y)
    (hNeg : Tendsto (fun n : ℕ ↦ B (-(n:ℝ))) atTop (𝓝 0))
    (hPos : Tendsto (fun n : ℕ ↦ B (n:ℝ)) atTop (𝓝 0))
    (hEnd : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ f (((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*Complex.I)) atTop (𝓝 0)) :
    (∫ y : ℝ, f ((a:ℂ)+(y:ℂ)*Complex.I)) = 0 := by
  have hf (x : ℝ) (hx : x ≤ a) : Continuous (fun y : ℝ ↦ f ((x:ℂ)+(y:ℂ)*Complex.I)) := by
    refine hD.continuousOn.comp_continuous (by fun_prop) ?_
    intro y
    simpa only [mem_ofPred,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero] using hx
  have hI (x : ℝ) (hx : x ≤ a) : Integrable (fun y : ℝ ↦ f ((x:ℂ)+(y:ℂ)*Complex.I)) :=
    hB.mono' (hf x hx).aestronglyMeasurable (ae_of_all _ (hBound x hx))
  have hV (x : ℝ) (hx : x ≤ a) : Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral f x n) atTop
      (𝓝 (∫ y : ℝ, f ((x:ℂ)+(y:ℂ)*Complex.I))) :=
    intervalIntegral_tendsto_integral (hI x hx) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hH {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ B (s n)) atTop (𝓝 0)) (x : ℝ) (hx : x ≤ a) :
      Tendsto (fun n ↦ ∫ u in x..a, f ((u:ℂ)+(s n:ℂ)*Complex.I)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa only [zero_mul] using hs.mul_const |a-x|)
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hx] at hu
    exact hBound u hu.2 (s n)
  have hEq (n : ℕ) : (∫ y : ℝ, f ((a:ℂ)+(y:ℂ)*Complex.I)) =
      ∫ y : ℝ, f (((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*Complex.I) := by
    have hn : a-(n:ℝ) ≤ a := sub_le_self _ (Nat.cast_nonneg n)
    exact verticalIntegral_limits_eq_of_horizontal_decay hn (hD.mono fun z hz ↦ hz.2)
      (hV _ hn) (hV _ le_rfl) (by simpa only [Complex.ofReal_neg] using hH hNeg _ hn) (hH hPos _ hn)
  have hlim := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun n ↦ (hf _ (sub_le_self a (Nat.cast_nonneg n))).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ (hBound _ (sub_le_self a (Nat.cast_nonneg n))))
    hB (ae_of_all _ hEnd)
  simp only [integral_zero] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ hEq n) hlim

theorem norm_vertical_sub (a y : ℝ) (p : ℂ) :
    ‖(a:ℂ)+(y:ℂ)*Complex.I-p‖^2 = (a-p.re)^2+(y-p.im)^2 := by
  have he : (a:ℂ)+(y:ℂ)*Complex.I-p = ((a-p.re:ℝ):ℂ)+((y-p.im:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im]
  rw [he,Complex.sq_norm,Complex.normSq_add_mul_I]

theorem integrable_inv_sq_shift {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    Integrable (fun y : ℝ ↦ (δ^2+(y-c)^2)⁻¹) := by
  have h := (integrable_inv_one_add_mul_sq (inv_ne_zero hδ.ne')).comp_sub_right c
  convert h.const_mul (δ^2)⁻¹ using 1
  ext y
  field_simp [hδ.ne',show 0 < δ^2+(y-c)^2 by positivity,show 0 < 1+(δ⁻¹*(y-c))^2 by positivity]

/-- Integrating a principal part against a Cauchy resolvent gives zero
on a vertical line lying strictly to the left of both poles. -/
theorem integrable_vertical_principalPart_mul_inv_and_integral_eq_zero (p q : ℂ) {a : ℝ}
    (hp : a < p.re) (hq : a < q.re) (m : ℕ) :
    let K : ℝ → ℂ := fun y ↦ (((a:ℂ)+(y:ℂ)*Complex.I-p)⁻¹)^(m+1)*
        ((a:ℂ)+(y:ℂ)*Complex.I-q)⁻¹
    Integrable K ∧ (∫ y : ℝ, K y) = 0 := by
  intro K
  let f (z : ℂ) := ((z-p)⁻¹)^(m+1)*(z-q)⁻¹
  let δ := min (p.re-a) (q.re-a)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hp) (sub_pos.mpr hq)
  have hδp : δ ≤ p.re-a := min_le_left _ _
  have hδq : δ ≤ q.re-a := min_le_right _ _
  let G (r : ℂ) (y : ℝ) := (δ^2+(y-r.im)^2)⁻¹
  let B (y : ℝ) := (δ⁻¹)^m*(G p y+G q y)/2
  have hBI : Integrable B := ((integrable_inv_sq_shift hδ p.im).add
    (integrable_inv_sq_shift hδ q.im)).const_mul _ |>.div_const _
  have hD : DifferentiableOn ℂ f {z | z.re ≤ a} := by
    intro z hz
    have hn (r : ℂ) (hr : a < r.re) : z-r ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h] at hz
      exact hr.not_ge hz
    exact ((((differentiableAt_id.sub_const p).inv (hn p hp)).pow _).mul
      ((differentiableAt_id.sub_const q).inv (hn q hq))).differentiableWithinAt
  have hNorm (r : ℂ) (hr : δ ≤ r.re-a) (x y : ℝ) (hx : x ≤ a) :
      δ^2+(y-r.im)^2 ≤ ‖(x:ℂ)+(y:ℂ)*Complex.I-r‖^2 := by
    rw [norm_vertical_sub]
    nlinarith [sq_nonneg (r.re-x-δ),mul_nonneg hδ.le (show 0 ≤ r.re-x-δ by linarith)]
  have hn (r : ℂ) (hr : δ ≤ r.re-a) (x y : ℝ) (hx : x ≤ a) :
      ‖((x:ℂ)+(y:ℂ)*Complex.I-r)⁻¹‖ ≤ δ⁻¹ ∧
        ‖((x:ℂ)+(y:ℂ)*Complex.I-r)⁻¹‖^2 ≤ G r y := by
    have h := hNorm r hr x y hx
    have h₀ : δ ≤ ‖(x:ℂ)+(y:ℂ)*Complex.I-r‖ := by
      nlinarith [norm_nonneg ((x:ℂ)+(y:ℂ)*Complex.I-r),sq_nonneg (y-r.im)]
    rw [norm_inv,inv_pow]
    exact ⟨inv_anti₀ hδ h₀,inv_anti₀ (by positivity) h⟩
  have hBound (x : ℝ) (hx : x ≤ a) (y : ℝ) : ‖f ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ B y := by
    let A := ‖((x:ℂ)+(y:ℂ)*Complex.I-p)⁻¹‖
    let C := ‖((x:ℂ)+(y:ℂ)*Complex.I-q)⁻¹‖
    have hA := hn p hδp x y hx
    have hC := hn q hδq x y hx
    have hAC : A*C ≤ (G p y+G q y)/2 := by
      nlinarith only [show (A-C)^2 ≥ 0 by positivity,hA.2,hC.2]
    unfold f
    rw [norm_mul,norm_pow,pow_succ,mul_assoc]
    change A^m*(A*C) ≤ B y
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA.1 _) hAC (by positivity) (by positivity)).trans_eq
      (by unfold B; ring)
  have hG {s : ℕ → ℝ} (hs : Tendsto s atTop atTop ∨ Tendsto s atTop atBot) (r : ℂ) :
      Tendsto (fun n ↦ G r (s n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (s n-r.im)^2) atTop atTop := by
      rcases hs with h | h
      · have he : Tendsto (fun n ↦ s n-r.im) atTop atTop := by
          simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-r.im) h
        exact (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp he
      · have he : Tendsto (fun n ↦ s n-r.im) atTop atBot := by
          simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_right atTop (-r.im) h
        have h' := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_neg_atBot_atTop.comp he)
        simpa only [Function.comp_def,neg_sq] using h'
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ h)
  have hClosed {s : ℕ → ℝ} (hs : Tendsto s atTop atTop ∨ Tendsto s atTop atBot) :
      Tendsto (fun n ↦ B (s n)) atTop (𝓝 0) := by
    simpa only [B,zero_add,mul_zero,zero_div] using ((hG hs p).add (hG hs q)).const_mul ((δ⁻¹)^m) |>.div_const 2
  have hEnd (y : ℝ) : Tendsto (fun n : ℕ ↦ f (((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*Complex.I)) atTop (𝓝 0) := by
    have hS (r : ℂ) (ha : a < r.re) :
        Tendsto (fun n : ℕ ↦ (((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*Complex.I-r)⁻¹) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (g := fun n : ℕ ↦ (r.re-a+(n:ℝ))⁻¹)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [norm_inv]
        apply inv_anti₀ (show 0 < r.re-a+(n:ℝ) from ?_)
        · have hr := Complex.abs_re_le_norm (((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*Complex.I-r)
          simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
            Complex.mul_re,mul_zero,zero_mul,sub_zero,add_zero] at hr
          exact (show r.re-a+(n:ℝ) = -(a-(n:ℝ)-r.re) by ring).le.trans ((neg_le_abs _).trans hr)
        · linarith [Nat.cast_nonneg (α := ℝ) n]
      · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    simpa only [f,mul_zero] using ((hS p hp).pow (m+1)).mul (hS q hq)
  have mK : Continuous K := by
    refine hD.continuousOn.comp_continuous (by fun_prop) ?_
    intro y
    simp [Complex.add_re,Complex.mul_re]
  exact ⟨hBI.mono' mK.aestronglyMeasurable (ae_of_all _ (hBound a le_rfl)),
    verticalIntegral_eq_zero_of_left_envelope hD hBI hBound
      (hClosed (Or.inr (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
      (hClosed (Or.inl tendsto_natCast_atTop_atTop)) hEnd⟩

end HalfSpaceKPZ.Polymer
