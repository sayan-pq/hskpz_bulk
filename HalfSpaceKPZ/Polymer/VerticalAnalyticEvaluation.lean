module

public import HalfSpaceKPZ.Polymer.ACQLeftMixedResidueShift
import HalfSpaceKPZ.Polymer.VerticalCauchyProjection

/-! # Evaluation by closing a vertical contour left of a right pole -/

public section

open Complex Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem integral_left_two_cauchy_mul_eq_zero {p q : ℂ} {a M : ℝ} {g : ℂ → ℂ}
    (hp : a < p.re) (hq : a < q.re) (hM : 0 ≤ M)
    (hg : ∀ z, z.re ≤ a → AnalyticAt ℂ g z) (hB : ∀ z, z.re ≤ a → ‖g z‖ ≤ M) :
    (∫ y : ℝ, g ((a:ℂ)+(y:ℂ)*I) *
      ((((a:ℂ)+(y:ℂ)*I)-p)⁻¹ * (((a:ℂ)+(y:ℂ)*I)-q)⁻¹)) = 0 := by
  let f (z : ℂ) := g z*((z-p)⁻¹*(z-q)⁻¹)
  let δ := min (p.re-a) (q.re-a)
  let D (w : ℂ) (y : ℝ) := (δ^2+(y-w.im)^2)⁻¹
  let B (y : ℝ) := M*(D p y+D q y)/2
  have hδ : 0 < δ := lt_min (sub_pos.mpr hp) (sub_pos.mpr hq)
  have hBInt : Integrable B :=
    (((integrable_inv_sq_shift hδ p.im).add (integrable_inv_sq_shift hδ q.im)).const_mul M).div_const 2
  have hD : DifferentiableOn ℂ f {z | z.re ≤ a} := by
    intro z hz
    have hInv (w : ℂ) (hw : a < w.re) : DifferentiableAt ℂ (fun t : ℂ ↦ (t-w)⁻¹) z :=
      (differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr fun e ↦ hw.not_ge (by
        change z.re ≤ a at hz
        change z = w at e
        rwa [e] at hz))
    exact ((hg z hz).differentiableAt.mul ((hInv p hp).mul (hInv q hq))).differentiableWithinAt
  have hRe (x y : ℝ) : ((x:ℂ)+(y:ℂ)*I).re = x := by simp [Complex.add_re,Complex.mul_re]
  have hDom (x : ℝ) (hx : x ≤ a) (y : ℝ) : ‖f ((x:ℂ)+(y:ℂ)*I)‖ ≤ B y := by
    let z : ℂ := (x:ℂ)+(y:ℂ)*I
    have hz : z.re ≤ a := by rw [show z.re = x from hRe _ _]; exact hx
    have hInv (w : ℂ) (hw : δ ≤ w.re-a) : ‖(z-w)⁻¹‖^2 ≤ D w y := by
      change ‖(((x:ℂ)+(y:ℂ)*I)-w)⁻¹‖^2 ≤ D w y
      rw [norm_inv,inv_pow,norm_vertical_sub]
      have hSq : δ^2 ≤ (w.re-x)^2 :=
        pow_le_pow_left₀ hδ.le (by linarith) _
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hPair : ‖(z-p)⁻¹‖*‖(z-q)⁻¹‖ ≤ (D p y+D q y)/2 := by
      nlinarith only [sq_nonneg (‖(z-p)⁻¹‖-‖(z-q)⁻¹‖),
        hInv p (min_le_left _ _),hInv q (min_le_right _ _)]
    simp only [f,B,norm_mul]
    exact (mul_le_mul (hB z hz) hPair (by positivity) hM).trans_eq (by ring)
  have hTail (s : ℕ → ℝ) (hs : Tendsto s atTop atTop ∨ Tendsto s atTop atBot) :
      Tendsto (fun n ↦ B (s n)) atTop (𝓝 0) := by
    have hT (w : ℂ) : Tendsto (fun n ↦ D w (s n)) atTop (𝓝 0) := by
      have hShift : Tendsto (fun n ↦ s n-w.im) atTop atTop ∨
          Tendsto (fun n ↦ s n-w.im) atTop atBot :=
        by
          rcases hs with h | h
          · exact Or.inl (by simpa only [sub_eq_add_neg] using
              tendsto_atTop_add_const_right atTop (-w.im) h)
          · exact Or.inr (by simpa only [sub_eq_add_neg] using
              tendsto_atBot_add_const_right atTop (-w.im) h)
      have hSq : Tendsto (fun n ↦ (s n-w.im)^2) atTop atTop := by
        rcases hShift with h|h
        · exact (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h
        · have ht := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_neg_atBot_atTop.comp h)
          simpa only [Function.comp_def,neg_sq] using ht
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ hSq)
    simpa only [B,add_zero,mul_zero,zero_div] using (((hT p).add (hT q)).const_mul M).div_const 2
  have hEnd (y : ℝ) :
      Tendsto (fun n : ℕ ↦ f (((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*I)) atTop (𝓝 0) := by
    let z (n : ℕ) : ℂ := (((a-(n:ℝ):ℝ):ℂ)+(y:ℂ)*I)
    have hZ (n : ℕ) : (z n).re = a-(n:ℝ) := hRe _ _
    have hInv (w : ℂ) (hw : a < w.re) (n : ℕ) : ‖(z n-w)⁻¹‖ ≤ (w.re-a+(n:ℝ))⁻¹ := by
      have h := Complex.abs_re_le_norm (z n-w)
      rw [Complex.sub_re,hZ] at h
      rw [norm_inv]
      exact inv_anti₀ (by positivity)
        ((show w.re-a+(n:ℝ) ≤ -(a-(n:ℝ)-w.re) by ring_nf; rfl).trans ((neg_le_abs _).trans h))
    have hT (w : ℂ) : Tendsto (fun n : ℕ ↦ (w.re-a+(n:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n : ℕ ↦
      M*((p.re-a+(n:ℝ))⁻¹*(q.re-a+(n:ℝ))⁻¹)) (fun n ↦ ?_) ?_
    · change ‖f (z n)‖ ≤ _
      have hz : (z n).re ≤ a := by rw [hZ]; exact sub_le_self _ (Nat.cast_nonneg _)
      simp only [f,norm_mul]
      exact mul_le_mul (hB _ hz) (mul_le_mul (hInv p hp n) (hInv q hq n)
        (norm_nonneg _) (by positivity)) (by positivity) hM
    · simpa only [mul_zero] using ((hT p).mul (hT q)).const_mul M
  exact verticalIntegral_eq_zero_of_left_envelope hD hBInt hDom
    (hTail _ (Or.inr (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
    (hTail _ (Or.inl tendsto_natCast_atTop_atTop)) hEnd

/-- A vertical Cauchy projection evaluates a bounded holomorphic
function at its left pole when its other pole is to the right. -/
theorem integral_leftCauchyProjection_eval {p q : ℂ} {a M : ℝ} {g : ℂ → ℂ}
    (hp : p.re < a) (hq : a < q.re) (hM : 0 ≤ M)
    (hg : ∀ z, z.re ≤ a → AnalyticAt ℂ g z) (hB : ∀ z, z.re ≤ a → ‖g z‖ ≤ M) :
    (∫ y : ℝ, g ((a:ℂ)+(y:ℂ)*I)*((q-((a:ℂ)+(y:ℂ)*I))⁻¹*
        (((a:ℂ)+(y:ℂ)*I)-p)⁻¹)) =
      (2*π:ℝ)*g p*(q-p)⁻¹ := by
  let b := p.re-1
  have hb : b < p.re := by unfold b; linarith
  have hbq : b < q.re := (hb.trans hp).trans hq
  have hZero := integral_left_two_cauchy_mul_eq_zero (p := p) (q := q) hb hbq hM
    (fun z hz ↦ hg z (hz.trans (hb.trans hp).le)) (fun z hz ↦ hB z (hz.trans (hb.trans hp).le))
  have h := integral_boundedAnalytic_mul_two_cauchy_sub_eq_residue (p := p) (q := q)
    hb hp (Or.inr hq) hM (fun z hz ↦ hg z hz.2) (fun z hz ↦ hB z hz.2)
  dsimp only at h
  rw [hZero,sub_zero] at h
  have hFlip (z : ℂ) : g z*((q-z)⁻¹*(z-p)⁻¹) = -(g z*((z-p)⁻¹*(z-q)⁻¹)) := by
    rw [show q-z = -(z-q) by ring,inv_neg]
    ring
  simp_rw [hFlip,integral_neg,h,show p-q = -(q-p) by ring,inv_neg]
  push_cast
  ring

end HalfSpaceKPZ.Polymer
