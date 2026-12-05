module

public import HalfSpaceKPZ.Polymer.ACQLeftMixedContraction
public import HalfSpaceKPZ.Polymer.ACQParallelMellinEnvelope
import HalfSpaceKPZ.Polymer.VerticalLaurentPole

/-! # The integrated contraction at an isolated mixed Cauchy pole -/

public section

open Complex Filter Finset MeasureTheory Metric Set
open scoped Topology Interval

namespace HalfSpaceKPZ.Polymer

private theorem cauchyGap_norm_ge {q z : ℂ} {a b : ℝ}
    (hq : q.re < a ∨ b < q.re) (hz : z.re ∈ Icc a b) :
    0 < min |a-q.re| |b-q.re| ∧ min |a-q.re| |b-q.re| ≤ ‖z-q‖ := by
  have h := Complex.abs_re_le_norm (z-q)
  rw [Complex.sub_re] at h
  rcases hq with hq|hq
  · have h₁ : 0 < a-q.re := by linarith
    have h₂ : 0 < b-q.re := by linarith [hz.1,hz.2]
    refine ⟨lt_min (abs_pos.mpr h₁.ne') (abs_pos.mpr h₂.ne'),?_⟩
    exact (min_le_left _ _).trans ((by rw [abs_of_pos h₁]; linarith [hz.1] :
      |a-q.re| ≤ z.re-q.re).trans ((le_abs_self _).trans h))
  · have h₁ : a-q.re < 0 := by linarith [hz.1,hz.2]
    have h₂ : b-q.re < 0 := by linarith
    refine ⟨lt_min (abs_pos.mpr h₁.ne) (abs_pos.mpr h₂.ne),?_⟩
    exact (min_le_right _ _).trans ((by rw [abs_of_neg h₂]; linarith [hz.2] :
      |b-q.re| ≤ -(z.re-q.re)).trans ((neg_le_abs _).trans h))

/-- The two Cauchy factors give vertical integrability and horizontal
decay. Only the first pole is crossed in this contour move. -/
theorem integral_boundedAnalytic_mul_two_cauchy_sub_eq_residue
    {p q : ℂ} {a b M : ℝ} {g : ℂ → ℂ}
    (ha : a < p.re) (hb : p.re < b) (hq : q.re < a ∨ b < q.re)
    (hM : 0 ≤ M) (hg : ∀ z, z.re ∈ Icc a b → AnalyticAt ℂ g z)
    (hB : ∀ z, z.re ∈ Icc a b → ‖g z‖ ≤ M) :
    let K (z : ℂ) := g z*((z-p)⁻¹*(z-q)⁻¹)
    (∫ y : ℝ, K ((b:ℂ)+(y:ℂ)*I)) - (∫ y : ℝ, K ((a:ℂ)+(y:ℂ)*I)) =
      2*(Real.pi:ℂ)*(g p*(p-q)⁻¹) := by
  intro K
  let l := a-p.re
  let r := b-p.re
  let c := min (-l) r
  let δ := min |a-q.re| |b-q.re|
  let G (z : ℂ) := g (z+p)*(z+p-q)⁻¹
  let z (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I
  have hl : l < 0 := sub_neg.mpr ha
  have hr : 0 < r := sub_pos.mpr hb
  have hc : 0 < c := lt_min (neg_pos.mpr hl) hr
  have hδ : 0 < δ := (cauchyGap_norm_ge (z := p) hq ⟨ha.le,hb.le⟩).1
  have hLa : l ≤ -c := by unfold c; linarith [min_le_left (-l) r]
  have hRb : c ≤ r := min_le_right _ _
  have hZre (x y : ℝ) : (z x y).re = x := by simp [z,Complex.add_re,Complex.mul_re]
  have hZim (x y : ℝ) : (z x y).im = y := by simp [z,Complex.add_im,Complex.mul_im]
  have hStrip (w : ℂ) (hw : w.re ∈ Icc l r) : (w+p).re ∈ Icc a b := by
    rw [Complex.add_re]
    exact ⟨by linarith only [hw.1,show l = a-p.re from rfl],
      by linarith only [hw.2,show r = b-p.re from rfl]⟩
  have hG (w : ℂ) (hw : w.re ∈ Icc l r) : AnalyticAt ℂ G w := by
    have hDiff : AnalyticAt ℂ (fun z : ℂ ↦ z+p-q) w :=
      (analyticAt_id.add analyticAt_const).sub analyticAt_const
    have hNe := norm_pos_iff.mp (hδ.trans_le (cauchyGap_norm_ge hq (hStrip w hw)).2)
    exact ((hg _ (hStrip w hw)).comp (f := fun w : ℂ ↦ w+p)
      (analyticAt_id.add analyticAt_const)).mul (hDiff.inv hNe)
  have hGK (w : ℂ) : G w/w^1 = K (w+p) := by
    simp only [G,K,pow_one,show w+p-p = w by ring,div_eq_mul_inv]
    ring
  have hIn (x : ℝ) (hx : x = l ∨ x = r) : Integrable (fun y : ℝ ↦ G (z x y)/(z x y)^1) := by
    have hxI : x ∈ Icc l r := by
      rcases hx with h|h <;> rw [h]
      · exact left_mem_Icc.mpr (hl.le.trans hr.le)
      · exact right_mem_Icc.mpr (hl.le.trans hr.le)
    have hxc : c ≤ |x| := by
      rcases hx with e|e
      · rw [e,abs_of_neg hl]; exact min_le_left _ _
      · rw [e,abs_of_pos hr]; exact hRb
    have hW (y : ℝ) : (z x y).re ∈ Icc l r := by rw [hZre]; exact hxI
    have hW₀ (y : ℝ) : z x y ≠ 0 := norm_pos_iff.mp (hc.trans_le
      (hxc.trans (by simpa only [hZre] using Complex.abs_re_le_norm (z x y))))
    have hCont : Continuous (fun y : ℝ ↦ G (z x y)/(z x y)^1) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hCy : ContinuousAt (z x) y := by unfold z; fun_prop
      exact ((hG _ (hW y)).continuousAt.comp_of_eq hCy rfl).div (hCy.pow _)
        (pow_ne_zero _ (hW₀ y))
    let A (y : ℝ) := (c^2+y^2)⁻¹
    let B (y : ℝ) := (δ^2+(y-(q.im-p.im))^2)⁻¹
    have hIA : Integrable A := (integrable_inv_sq_shift hc 0).congr
      (ae_of_all _ fun y ↦ by simp only [A,sub_zero])
    have hIB : Integrable B := integrable_inv_sq_shift hδ (q.im-p.im)
    refine (((hIA.add hIB).const_mul M).div_const 2).mono' hCont.aestronglyMeasurable ?_
    refine ae_of_all _ fun y ↦ ?_
    let u := z x y
    have hR₀ : ‖u⁻¹‖^2 ≤ A y := by
      have hN := norm_vertical_sub x y (0:ℂ)
      simp only [sub_zero,Complex.zero_re,Complex.zero_im] at hN
      have hC := pow_le_pow_left₀ hc.le hxc 2
      rw [sq_abs] at hC
      rw [norm_inv,inv_pow,show ‖u‖^2 = x^2+y^2 from hN]
      exact inv_anti₀ (by positivity) (by linarith)
    have hR₁ : ‖(u+p-q)⁻¹‖^2 ≤ B y := by
      have hG' := cauchyGap_norm_ge hq (hStrip u (hW y))
      have he : u+p-q = (x:ℂ)+(y:ℂ)*I-(q-p) := by unfold u z; ring
      have hN := norm_vertical_sub x y (q-p)
      have hGap : δ ≤ |x-(q-p).re| := by
        rcases hq with hq|hq
        · refine (min_le_left _ _).trans ?_
          rw [abs_of_pos (sub_pos.mpr hq),Complex.sub_re]
          exact (by linarith only [hxI.1,show l = a-p.re from rfl] :
            a-q.re ≤ x-(q.re-p.re)).trans (le_abs_self _)
        · refine (min_le_right _ _).trans ?_
          rw [abs_of_neg (sub_neg.mpr hq),Complex.sub_re]
          exact (by linarith only [hxI.2,show r = b-p.re from rfl] :
            -(b-q.re) ≤ -(x-(q.re-p.re))).trans (neg_le_abs _)
      have hP := pow_le_pow_left₀ hδ.le hGap 2
      rw [sq_abs] at hP
      rw [norm_inv,inv_pow,he,hN,Complex.sub_im]
      exact inv_anti₀ (by positivity) (by linarith)
    have hProd : ‖u⁻¹‖*‖(u+p-q)⁻¹‖ ≤ (A y+B y)/2 := by
      nlinarith only [sq_nonneg (‖u⁻¹‖-‖(u+p-q)⁻¹‖),hR₀,hR₁]
    change ‖G u/u^1‖ ≤ M*(A y+B y)/2
    simp only [G,pow_one,div_eq_mul_inv,norm_mul]
    rw [mul_assoc,mul_comm ‖(u+p-q)⁻¹‖]
    exact (mul_le_mul (hB _ (hStrip u (hW y))) hProd (by positivity) hM).trans_eq (by ring)
  have hHor (σ : ℝ) (hσ : |σ| = 1) :
      Tendsto (fun n : ℕ ↦ ∫ x in l..r, G (z x (σ*(n:ℝ)))/(z x (σ*(n:ℝ)))^1)
        atTop (𝓝 0) := by
    have hL : Tendsto (fun n : ℕ ↦ |r-l| * (M*δ⁻¹*(n:ℝ)⁻¹)) atTop (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul,mul_zero] using ((hi.const_mul (M*δ⁻¹)).const_mul |r-l|)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hL
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq (mul_comm _ _)
    intro x hx
    rw [uIoc_of_le (hl.le.trans hr.le)] at hx
    let u := z x (σ*(n:ℝ))
    have hu : u.re ∈ Icc l r := by rw [show u.re = x from hZre _ _]; exact ⟨hx.1.le,hx.2⟩
    have hBq : ‖(u+p-q)⁻¹‖ ≤ δ⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hδ (cauchyGap_norm_ge hq (hStrip u hu)).2
    have hBu : ‖u⁻¹‖ ≤ (n:ℝ)⁻¹ := by
      rw [norm_inv]
      have he := Complex.abs_im_le_norm u
      have hh : |u.im| = n := by rw [show u.im = _ from hZim _ _,abs_mul,hσ,one_mul,abs_of_pos hnR]
      exact inv_anti₀ hnR (hh ▸ he)
    change ‖G u/u^1‖ ≤ M*δ⁻¹*(n:ℝ)⁻¹
    simp only [G,pow_one,div_eq_mul_inv,norm_mul]
    exact mul_le_mul (mul_le_mul (hB _ (hStrip u hu)) hBq (norm_nonneg _) hM)
      hBu (norm_nonneg _) (by positivity)
  have hRect := circleIntegral_div_pow_eq_verticalIntegral_sub G 0 hl hr hc hLa hRb
    (fun w hwl hwr ↦ hG w ⟨hwl,hwr⟩) (hIn l (Or.inl rfl)) (hIn r (Or.inr rfl))
    (by simpa only [z,neg_one_mul,Complex.ofReal_neg,Complex.ofReal_natCast] using hHor (-1) (by norm_num))
    (by simpa only [z,one_mul,Complex.ofReal_natCast] using hHor 1 (by norm_num))
  have hOn : DifferentiableOn ℂ G (closedBall 0 c) := by
    intro w hw
    rw [mem_closedBall,dist_zero_right] at hw
    have hRe := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
    exact (hG w ⟨hLa.trans hRe.1,hRe.2.trans hRb⟩).differentiableAt.differentiableWithinAt
  have hCirc := hOn.circleIntegral_one_div_sub_center_pow_smul hc 0
  have hCirc' : (∮ w in C(0,c), G w/w^1) = 2*(Real.pi:ℂ)*I*G 0 := by
    convert hCirc using 1
    · apply circleIntegral.integral_congr hc.le
      intro w _
      simp only [Nat.zero_add,pow_one,sub_zero,div_eq_mul_inv,smul_eq_mul,mul_one,mul_comm]
    · simp only [smul_eq_mul,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [hCirc'] at hRect
  have hI (x : ℝ) : (∫ y : ℝ, G (z (x-p.re) y)/(z (x-p.re) y)^1) =
      ∫ y : ℝ, K (z x y) := by
    simp_rw [hGK]
    have hZ (y : ℝ) : z (x-p.re) y+p = z x (y+p.im) := by
      apply Complex.ext <;> simp [z,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]
    simp_rw [hZ]
    exact (measurePreserving_add_right (volume : Measure ℝ) p.im).integral_comp'
      (f := MeasurableEquiv.addRight p.im) (fun y ↦ K (z x y))
  change I*((∫ y : ℝ, G (z r y)/(z r y)^1)-(∫ y : ℝ, G (z l y)/(z l y)^1)) = _ at hRect
  rw [hI b,hI a] at hRect
  refine mul_left_cancel₀ I_ne_zero ?_
  calc
    _ = 2*(Real.pi:ℂ)*I*G 0 := hRect
    _ = _ := by simp only [G,zero_add]; ring

end HalfSpaceKPZ.Polymer
