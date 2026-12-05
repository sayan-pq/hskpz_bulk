module

public import HalfSpaceKPZ.Polymer.ACQInitialContourFredholm
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds

/-! # The absolute envelope on the finite log-gamma Fredholm contours -/

public section

open Finset Real Metric MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- Uniform polynomial growth of the Mellin factor on the right initial
vertical line, with real parts of all reflected Gamma factors in a
common compact interval. -/
theorem exists_uniform_logGammaMellinFactor_bound_vertical (n : ℕ)
    (r : ℝ) {a b l u : ℝ} (hab : a ≤ b) (hl : 0 < l) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, ∀ (α ν : Fin (n+1) → ℝ),
      (∀ j, α j < b) → (∀ k, α k-1 < a) → (∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) →
      (∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u) → ∀ y : ℝ,
      ‖logGammaMellinFactor α ν r ((b:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K := by
  obtain ⟨D,hD,K,hΓ⟩ := exists_uniform_logGammaResidueProfile_bound n r (u := u) hl
  refine ⟨D/π,by positivity,K,?_⟩
  intro α ν hright ha hν hα y
  let w := (b:ℂ)+(y:ℂ)*Complex.I
  have hw : w.re = b := by simp [w,Complex.add_re,Complex.mul_re]
  let z := (α 0:ℂ)-w
  have hz : z.re = α 0-b := by rw [Complex.sub_re,Complex.ofReal_re,hw]
  have hz_lo : -1 < z.re := by rw [hz]; linarith [(hα 0).1]
  have hz_hi : z.re < 0 := by rw [hz]; linarith [hright 0]
  have hz0 : z ≠ 0 := by intro h; rw [h,Complex.zero_re] at hz_hi; exact (lt_irrefl _ hz_hi)
  have hs := complex_sin_pi_mul_ne_zero_of_strip hz_lo (hz_hi.trans one_pos) hz0
  have hW : w ≠ (α 0:ℂ) := by
    intro h
    exact (hright 0).ne' (by simpa only [hw,Complex.ofReal_re] using congrArg Complex.re h)
  have hEq := logGammaMellinFactor_mul_sine_eq α ν r 0 (w := w)
    (by rw [hw]; exact (ha 0).trans_le hab) hW
  change ((π:ℂ)/Complex.sin ((π:ℂ)*z))*logGammaMellinFactor α ν r w = _ at hEq
  have hF : logGammaMellinFactor α ν r w =
      -(logGammaResidueProfile α ν r 0 w)*Complex.sin ((π:ℂ)*z)/(π:ℂ) := by
    have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    apply (eq_div_iff hπ).mpr
    rw [div_mul_eq_mul_div] at hEq
    have hh := (div_eq_iff hs).mp hEq
    simpa only [mul_comm (π:ℂ)] using hh
  have hSin : ‖Complex.sin ((π:ℂ)*z)‖ ≤ exp (π*|y|) := by
    simpa [z,w,Complex.mul_im,Complex.add_im,Complex.sub_im,abs_mul,abs_of_pos pi_pos] using
      norm_complex_sin_le_exp_abs_im ((π:ℂ)*z)
  change ‖logGammaMellinFactor α ν r w‖ ≤ _
  rw [hF,norm_div,norm_mul,norm_neg,Complex.norm_of_nonneg pi_pos.le]
  refine (div_le_div_of_nonneg_right (mul_le_mul (hΓ α ν 0 ha hν hα b ⟨hab,le_rfl⟩ y)
    hSin (norm_nonneg _) (by positivity)) pi_pos.le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  have hzero : -π*|y|+π*|y|=0 := by ring
  rw [hzero,exp_zero,mul_one]
  ring

private theorem circle_re_bounds (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    c.re-R ≤ (circleMap c R t).re ∧ (circleMap c R t).re ≤ c.re+R := by
  have h := Complex.abs_re_le_norm (circleMap c R t-c)
  rw [Complex.sub_re,← dist_eq_norm,mem_sphere.mp (circleMap_mem_sphere c hR t),abs_le] at h
  constructor <;> linarith [h.1,h.2]

private theorem circle_im_bound (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    |(circleMap c R t).im| ≤ |c.im|+R := by
  have h := Complex.abs_im_le_norm (circleMap c R t-c)
  rw [Complex.sub_im,← dist_eq_norm,mem_sphere.mp (circleMap_mem_sphere c hR t)] at h
  calc
    _ = |c.im+((circleMap c R t).im-c.im)| := by congr 1; ring
    _ ≤ |c.im|+|(circleMap c R t).im-c.im| := abs_add_le _ _
    _ ≤ _ := by gcongr

private theorem exists_circle_invSine_envelope {b : ℝ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc_lo : b-1 < c.re-R) (hc_hi : c.re+R < b) :
    ∃ P : ℝ, 0 < P ∧ ∀ t y : ℝ,
      ‖(Complex.sin ((π:ℂ)*(circleMap c R t-((b:ℂ)+(y:ℂ)*Complex.I))))⁻¹‖ ≤
        P*exp (-π*|y|) := by
  let q := circleMap c R
  let w (y : ℝ) := (b:ℂ)+(y:ℂ)*Complex.I
  obtain ⟨S,hS,hSin⟩ := exists_norm_inv_sin_pi_mul_bound_Icc
    (a := c.re-R-b) (b := c.re+R-b) (by linarith) (by linarith) (by linarith)
  let P := S*exp (π*(|c.im|+R))
  refine ⟨P,by unfold P; positivity,?_⟩
  intro t y
  have hr := circle_re_bounds c hR t
  have h := hSin (q t-w y) (by
    rw [show (q t-w y).re = (q t).re-b by simp [w,Complex.sub_re,Complex.add_re,Complex.mul_re]]
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  refine h.trans ?_
  have hi : |y| ≤ |c.im|+R+|(q t-w y).im| := by
    have hI : (q t-w y).im = (q t).im-y := by simp [w,Complex.sub_im,Complex.add_im,Complex.mul_im]
    rw [hI]
    calc
      _ = |(q t).im-(q t).im+y| := by congr 1; ring
      _ = |(q t).im+(-(q t).im+y)| := by congr 1; ring
      _ ≤ |(q t).im|+|-(q t).im+y| := abs_add_le _ _
      _ = |(q t).im|+|(q t).im-y| := by rw [show -(q t).im+y = -((q t).im-y) by ring,abs_neg]
      _ ≤ _ := by gcongr; exact circle_im_bound c hR t
  unfold P
  rw [mul_assoc,← exp_add]
  gcongr
  nlinarith only [mul_le_mul_of_nonneg_left hi pi_pos.le]

/-- The circle factor is measurable and has an integrable vertical
envelope on the initial contour, with all constants allowed to depend on
the finite shape parameters and circle. -/
theorem circleLogGammaFactorA_measurable_and_envelope (n : ℕ) (α ν : Fin (n+1) → ℝ)
    (r : ℝ) {a b l u : ℝ} (hab : a ≤ b)
    (hright : ∀ j, α j < b) (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hNode : ∀ j, (α j:ℂ) ∈ ball c R)
    (hc_lo : b-1 < c.re-R) (hc_hi : c.re+R < b) (hcα : ∀ k, α k-1 < c.re-R) :
    Measurable (Function.uncurry (circleLogGammaFactorA α ν r b c R)) ∧
      ∃ D : ℝ → ℝ, Integrable D ∧ (∀ y, 0 ≤ D y) ∧
        (∀ t y, ‖circleLogGammaFactorA α ν r b c R t y‖ ≤ D y) := by
  let q := circleMap c R
  let w (y : ℝ) := (b:ℂ)+(y:ℂ)*Complex.I
  let F := logGammaMellinFactor α ν r
  have hbν (k : Fin (n+1)) : b < ν k := by linarith [(hν k).1]
  have hW (y : ℝ) : (w y).re = b := by simp [w,Complex.add_re,Complex.mul_re]
  have hFv (v : ℂ) (hv : v ∈ sphere c R) : ContinuousAt F v ∧ F v ≠ 0 := by
    have hr : c.re-R ≤ v.re ∧ v.re ≤ c.re+R := by
      have hE := Complex.abs_re_le_norm (v-c)
      rw [Complex.sub_re,← dist_eq_norm,mem_sphere.mp hv,abs_le] at hE
      constructor <;> linarith [hE.1,hE.2]
    have hνv (i) := (hr.2.trans_lt hc_hi).trans (hbν i)
    have hαv (i) := (hcα i).trans_le hr.1
    exact ⟨(differentiableAt_logGammaMellinFactor_of_strip α ν r v hνv hαv).continuousAt,
      logGammaMellinFactor_ne_zero_of_strip α ν r v hνv hαv fun i h ↦ by
        have he := mem_ball.mp (hNode i)
        rw [← h,mem_sphere.mp hv] at he
        exact (lt_irrefl _ he)⟩
  have hFw : Continuous (F ∘ w) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (differentiableAt_logGammaMellinFactor_of_strip α ν r (w y)
      (fun k ↦ by rw [hW]; exact hbν k)
      (fun k ↦ by rw [hW]; exact (ha k).trans_le hab)).continuousAt.comp
        (show Continuous w by unfold w; fun_prop).continuousAt
  have hFq : Continuous (F ∘ q) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hFv _ (circleMap_mem_sphere c hR.le t)).1.comp (continuous_circleMap c R).continuousAt
  have hFc : ContinuousOn (fun v : ℂ ↦ ‖(F v)⁻¹‖) (sphere c R) := by
    apply ContinuousOn.norm
    intro v hv
    exact ((hFv v hv).1.inv₀ (hFv v hv).2).continuousWithinAt
  obtain ⟨Mv,hMv⟩ := (isCompact_sphere c R).bddAbove_image hFc
  let M := 1+|Mv|
  have hM : 0 < M := by unfold M; positivity
  have hFB (t : ℝ) : ‖(F (q t))⁻¹‖ ≤ M :=
    (hMv (mem_image_of_mem _ (circleMap_mem_sphere c hR.le t))).trans (by unfold M; linarith [le_abs_self Mv])
  obtain ⟨N,hN,K,hFBulk⟩ := exists_uniform_logGammaMellinFactor_bound_vertical n r hab (u := u) hl
  have hFBulk' (y : ℝ) : ‖F (w y)‖ ≤ N*(1+|y|)^K := hFBulk α ν hright ha hν hα y
  obtain ⟨P,hP,hSine⟩ := exists_circle_invSine_envelope hR.le hc_lo hc_hi
  refine ⟨?_,?_⟩
  · change Measurable (fun p : ℝ × ℝ ↦
      ((2*(π:ℂ))⁻¹*(2*(π:ℂ)*Complex.I)⁻¹)*deriv (circleMap c R) p.1 *
        (((π:ℂ)/Complex.sin ((π:ℂ)*(q p.1-w p.2)))*F (w p.2)/F (q p.1)))
    have h₁ : Continuous (fun p : ℝ × ℝ ↦ F (w p.2)) := hFw.comp continuous_snd
    have h₂ : Continuous (fun p : ℝ × ℝ ↦ F (q p.1)) := hFq.comp continuous_fst
    have h₃ : Continuous (fun p : ℝ × ℝ ↦ deriv (circleMap c R) p.1) := by
      simp_rw [deriv_circleMap]
      fun_prop
    have h₄ : Measurable (fun p : ℝ × ℝ ↦ Complex.sin ((π:ℂ)*(q p.1-w p.2))) := by
      unfold q w
      fun_prop
    exact (measurable_const.mul h₃.measurable).mul
      (((measurable_const.div h₄).mul h₁.measurable).div h₂.measurable)
  · let V := ‖(2*(π:ℂ))⁻¹*(2*(π:ℂ)*Complex.I)⁻¹‖*R*π*P*N*M
    have hV : 0 ≤ V := by unfold V; positivity
    let D (y : ℝ) := V*(1+|y|)^K*exp (-π*|y|)
    refine ⟨D,?_,by intro y; unfold D; positivity,?_⟩
    · simpa only [D,mul_assoc] using (integrable_one_add_abs_pow_mul_exp_neg_abs K pi_pos).const_mul V
    intro t y
    have hDeriv : ‖deriv (circleMap c R) t‖ = R := by
      rw [deriv_circleMap,norm_mul,norm_circleMap_zero,Complex.norm_I,mul_one,abs_of_pos hR]
    change ‖(2*(π:ℂ))⁻¹*(2*(π:ℂ)*Complex.I)⁻¹*deriv (circleMap c R) t *
      (((π:ℂ)/Complex.sin ((π:ℂ)*(q t-w y)))*F (w y)/F (q t))‖ ≤ D y
    simp only [div_eq_mul_inv,norm_mul,Complex.norm_of_nonneg pi_pos.le,hDeriv]
    calc
      _ ≤ ‖(2*(π:ℂ))⁻¹‖ * ‖(2*(π:ℂ)*Complex.I)⁻¹‖ * R *
          ((π*(P*exp (-π*|y|)))*(N*(1+|y|)^K)*M) := by
        gcongr
        · exact hSine t y
        · exact hFBulk' y
        · exact hFB t
      _ = _ := by simp only [D,V,norm_mul]; ring

/-- A compact family of admissible row nodes shares an integrable
envelope for the circle factor, including coincident row nodes. -/
theorem exists_circleLogGammaFactorA_uniform_envelope (n : ℕ) (ν : Fin (n+1) → ℝ)
    (r : ℝ) {a b l u : ℝ} (hab : a ≤ b) (hl : 0 < l)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hc_lo : b-1 < c.re-R) (hc_hi : c.re+R < b)
    {S : Set (Fin (n+1) → ℝ)} (hS : IsCompact S)
    (hNode : ∀ α ∈ S, ∀ j, (α j:ℂ) ∈ ball c R)
    (ha : ∀ α ∈ S, ∀ k, α k-1 < a)
    (hα : ∀ α ∈ S, ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u)
    (hcα : ∀ α ∈ S, ∀ k, α k-1 < c.re-R) :
    ∃ D : ℝ → ℝ, Integrable D ∧ (∀ y, 0 ≤ D y) ∧
      ∀ α ∈ S, ∀ t y, ‖circleLogGammaFactorA α ν r b c R t y‖ ≤ D y := by
  let K₀ := S.prod (sphere c R)
  let F (x : (Fin (n+1) → ℝ) × ℂ) := logGammaMellinFactor x.1 ν r x.2
  have hK₀ : IsCompact K₀ := hS.prod (isCompact_sphere c R)
  have hνb (j : Fin (n+1)) : b < ν j := by linarith [(hν j).1]
  have hRe (z : ℂ) (hz : z ∈ sphere c R) : c.re-R ≤ z.re ∧ z.re ≤ c.re+R := by
    have h := Complex.abs_re_le_norm (z-c)
    rw [Complex.sub_re,← dist_eq_norm,mem_sphere.mp hz,abs_le] at h
    constructor <;> linarith [h.1,h.2]
  have hF : ContinuousOn F K₀ := by
    have hG (j : Fin (n+1)) :
        ContinuousOn (fun x : (Fin (n+1) → ℝ) × ℂ ↦ Complex.Gamma ((ν j:ℂ)-x.2)) K₀ := by
      intro x hx
      have hp : 0 < ((ν j:ℂ)-x.2).re := by
        rw [Complex.sub_re,Complex.ofReal_re]
        linarith [(hRe _ hx.2).2,hνb j]
      have hN (m : ℕ) : (ν j:ℂ)-x.2 ≠ -(m:ℂ) := by
        intro hm
        rw [hm,Complex.neg_re,Complex.natCast_re] at hp
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hArg : ContinuousAt (fun p : (Fin (n+1) → ℝ) × ℂ ↦ (ν j:ℂ)-p.2) x :=
        (by fun_prop : Continuous (fun p : (Fin (n+1) → ℝ) × ℂ ↦ (ν j:ℂ)-p.2)).continuousAt
      exact ((Complex.continuousAt_Gamma _ hN).comp'
        (f := fun p : (Fin (n+1) → ℝ) × ℂ ↦ (ν j:ℂ)-p.2) hArg).continuousWithinAt
    have hA (j : Fin (n+1)) :
        Continuous (fun x : (Fin (n+1) → ℝ) × ℂ ↦ (Complex.Gamma (x.2-(x.1 j:ℂ)))⁻¹) :=
      Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
    unfold F logGammaMellinFactor
    exact ((by fun_prop : Continuous (fun x : (Fin (n+1) → ℝ) × ℂ ↦
      Complex.exp ((log r:ℂ)*x.2))).continuousOn.mul
      (continuousOn_finsetProd _ fun j _ ↦ hG j)).mul
      (continuousOn_finsetProd _ fun j _ ↦ (hA j).continuousOn)
  have hF₀ (x : (Fin (n+1) → ℝ) × ℂ) (hx : x ∈ K₀) : F x ≠ 0 :=
    logGammaMellinFactor_ne_zero_of_strip _ _ _ _
      (fun j ↦ ((hRe _ hx.2).2.trans_lt hc_hi).trans (hνb j))
      (fun j ↦ (hcα _ hx.1 j).trans_le (hRe _ hx.2).1)
      (fun j h ↦ by
        have hh := mem_ball.mp (hNode _ hx.1 j)
        rw [← h,mem_sphere.mp hx.2] at hh
        exact (lt_irrefl _ hh))
  have hFc : ContinuousOn (fun x ↦ ‖(F x)⁻¹‖) K₀ := (hF.inv₀ hF₀).norm
  obtain ⟨Mv,hMv⟩ := hK₀.bddAbove_image hFc
  let M := 1+|Mv|
  have hM : 0 < M := by unfold M; positivity
  have hAt (α : Fin (n+1) → ℝ) (hαS : α ∈ S) (t : ℝ) :
      ‖(logGammaMellinFactor α ν r (circleMap c R t))⁻¹‖ ≤ M :=
    have hpt : (α,circleMap c R t) ∈ K₀ := ⟨hαS,circleMap_mem_sphere c hR.le t⟩
    have hb : ‖(F (α,circleMap c R t))⁻¹‖ ≤ Mv :=
      hMv (Set.mem_image_of_mem (fun x ↦ ‖(F x)⁻¹‖) hpt)
    hb.trans (by unfold M; linarith [le_abs_self Mv])
  obtain ⟨N,hN,k,hFw⟩ := exists_uniform_logGammaMellinFactor_bound_vertical n r hab (u := u) hl
  obtain ⟨P,hP,hSin⟩ := exists_circle_invSine_envelope hR.le hc_lo hc_hi
  let V := ‖(2*(π:ℂ))⁻¹*(2*(π:ℂ)*Complex.I)⁻¹‖*R*π*P*N*M
  have hV : 0 ≤ V := by unfold V; positivity
  let D (y : ℝ) := V*(1+|y|)^k*exp (-π*|y|)
  refine ⟨D,?_,by intro y; unfold D; positivity,?_⟩
  · simpa only [D,mul_assoc] using (integrable_one_add_abs_pow_mul_exp_neg_abs k pi_pos).const_mul V
  intro α hαS t y
  have hright (j : Fin (n+1)) : α j < b := by
    have h := (Complex.abs_re_le_norm ((α j:ℂ)-c)).trans_lt
      (by simpa only [mem_ball,dist_eq_norm] using hNode α hαS j)
    rw [Complex.sub_re,Complex.ofReal_re,abs_lt] at h
    linarith [h.2]
  have hD : ‖deriv (circleMap c R) t‖ = R := by
    rw [deriv_circleMap,norm_mul,norm_circleMap_zero,Complex.norm_I,mul_one,abs_of_pos hR]
  unfold circleLogGammaFactorA
  dsimp only
  simp only [div_eq_mul_inv,norm_mul,Complex.norm_of_nonneg pi_pos.le,hD]
  calc
    _ ≤ ‖(2*(π:ℂ))⁻¹‖*‖(2*(π:ℂ)*Complex.I)⁻¹‖*R *
        ((π*(P*exp (-π*|y|)))*(N*(1+|y|)^k)*M) := by
      gcongr
      · exact hSin t y
      · exact hFw α ν hright (ha α hαS) hν (hα α hαS) y
      · exact hAt α hαS t
    _ = _ := by simp only [D,V,norm_mul]; ring

/-- The exact finite initial Fredholm determinant, with all analytic
bounds discharged on the prescribed initial contours. -/
theorem circleLogGammaFredholm_eq_fixedNodeDet_and_truncates (n : ℕ) (α ν : Fin (n+1) → ℝ) (r : ℝ)
    {a b l u : ℝ} (hαinj : Function.Injective α) (hleft : ∀ j, a < α j)
    (hright : ∀ j, α j < b) (hl : 0 < l) (ha : ∀ k, α k-1 < a)
    (hν : ∀ k, l ≤ ν k-b ∧ ν k-a ≤ u) (hα : ∀ k, l ≤ 1+α k-b ∧ 1+α k-a ≤ u)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hNode : ∀ j, (α j:ℂ) ∈ ball c R)
    (hc_lo : b-1 < c.re-R) (hc_hi : c.re+R < b) (hcα : ∀ k, α k-1 < c.re-R) :
    (fredholmPlusDet (volume.restrict (Set.Ioc 0 (2*π))) (circleLogGammaKernel α ν r b c R) =
      (1+logGammaFixedNodeMatrix α ν r b).det) ∧
    ∀ k : ℕ, n+1 < k →
      fredholmPlusTerm (volume.restrict (Set.Ioc 0 (2*π))) (circleLogGammaKernel α ν r b c R) k = 0 := by
  obtain ⟨mA,D,hD,hD₀,hA⟩ := circleLogGammaFactorA_measurable_and_envelope n α ν r
    (le_of_lt ((hleft 0).trans (hright 0))) hright hl ha hν hα hR hNode hc_lo hc_hi hcα
  exact circleLogGammaFredholm_eq_fixedNodeDet_and_truncates_of_envelope n α ν r hαinj hleft hright hl ha hν hα
    hR hNode hc_lo hc_hi hcα mA D hD hD₀ hA

end HalfSpaceKPZ.Polymer
