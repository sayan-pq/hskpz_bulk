module

public import HalfSpaceKPZ.Polymer.ACQLeftResidueCycles
import HalfSpaceKPZ.Polymer.VerticalLaurentPole

/-! # The first higher sine-residue correction on the negative line -/

public section

open Complex Filter MeasureTheory Metric Set
open scoped Topology Interval

namespace HalfSpaceKPZ.Polymer

private noncomputable def realPole (p : ℝ) (z : ℂ) : ℂ := (z-(p:ℂ))⁻¹

private theorem realPole_norm_le {p x : ℝ} {z : ℂ} (hx : 0 < x) (hp : x ≤ p-z.re) :
    ‖realPole p z‖ ≤ x⁻¹ := by
  rw [realPole,norm_inv]
  refine inv_anti₀ hx ?_
  have h := Complex.abs_re_le_norm (z-(p:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at h
  exact hp.trans ((show p-z.re ≤ |z.re-p| by simpa only [neg_sub] using neg_le_abs (z.re-p)).trans h)

private theorem analyticAt_realPole {p : ℝ} {z : ℂ} (hz : z ≠ (p:ℂ)) :
    AnalyticAt ℂ (realPole p) z :=
  (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz)

/-- Numerator of the second-sine rational residue, centered at its only
negative-side pole. The Gamma power is the actual square rank (d+1). -/
@[expose] noncomputable def initialSecondSineResidueNumerator (d : ℕ) (γ r : ℝ) (z : ℂ) : ℂ :=
  (r:ℂ)^2*((z-1)⁻¹*(z-(γ:ℂ))⁻¹*(z-((γ-1:ℝ):ℂ))⁻¹)^(d+1)

private noncomputable def secondSineRegularFactor (d : ℕ) (γ r : ℝ) (z : ℂ) : ℂ :=
  (r:ℂ)^2*((realPole 0 z*realPole 1 z)^d*(realPole γ z*realPole (γ-1) z)^(d+1))

private theorem secondSineRegularFactor_mul (d : ℕ) (γ r : ℝ) (z : ℂ) :
    secondSineRegularFactor d γ r z*(realPole 0 z*realPole 1 z) =
      initialSecondSineResidueNumerator d γ r z/z^(d+1) := by
  simp only [secondSineRegularFactor,initialSecondSineResidueNumerator,realPole,Complex.ofReal_zero,Complex.ofReal_one,
    sub_zero,div_eq_mul_inv,mul_pow,pow_succ,inv_pow]
  ring

private theorem norm_secondSineRegularFactor_le (d : ℕ) {γ r : ℝ} (hγ : 2 ≤ γ) {z : ℂ}
    (hz : z.re ≤ 3/4) (hZ : 1/4 ≤ ‖z‖) :
    ‖secondSineRegularFactor d γ r z‖ ≤ |r|^2*((4*4:ℝ)^d*(4*4:ℝ)^(d+1)) := by
  have hP₀ : ‖realPole 0 z‖ ≤ 4 := by
    rw [realPole,Complex.ofReal_zero,sub_zero,norm_inv,show (4:ℝ) = (1/4:ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hZ
  have hP (p : ℝ) (hp : 1 ≤ p) : ‖realPole p z‖ ≤ 4 := by
    rw [show (4:ℝ) = (1/4:ℝ)⁻¹ by norm_num]
    exact realPole_norm_le (by norm_num) (by linarith)
  simp only [secondSineRegularFactor,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  gcongr
  · exact hP 1 le_rfl
  · exact hP γ (by linarith)
  · exact hP (γ-1) (by linarith)

private theorem analyticAt_initialSecondSineResidueNumerator (d : ℕ) {γ r : ℝ} (hγ : 2 ≤ γ)
    {z : ℂ} (hz : z.re < 1) : AnalyticAt ℂ (initialSecondSineResidueNumerator d γ r) z := by
  have hP (p : ℝ) (hp : 1 ≤ p) : AnalyticAt ℂ (realPole p) z :=
    analyticAt_realPole fun e ↦ (hz.trans_le hp).ne (by rw [e,Complex.ofReal_re])
  convert ((analyticAt_const (v := ((r:ℂ)^2))).mul ((((hP 1 le_rfl).mul (hP γ (by linarith))).mul
    (hP (γ-1) (by linarith))).pow (d+1))) using 1
  funext w
  simp only [initialSecondSineResidueNumerator,realPole,Complex.ofReal_one,Pi.mul_apply,Pi.pow_apply]

private theorem integral_initialSecondSineResidueNumerator_div_pow_eq (d : ℕ)
    {γ r : ℝ} (hγ : 2 ≤ γ) :
    let A := initialSecondSineResidueNumerator d γ r
    (∫ y : ℝ, A (((3/4:ℝ):ℂ)+(y:ℂ)*I)/(((3/4:ℝ):ℂ)+(y:ℂ)*I)^(d+1)) =
      2*(Real.pi:ℂ)*(iteratedDeriv d A 0/(d.factorial:ℂ)) := by
  intro A
  let L : ℝ := -(1/4)
  let R : ℝ := 3/4
  let c : ℝ := 1/4
  let M := |r|^2*((4*4:ℝ)^d*(4*4:ℝ)^(d+1))
  let z (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I
  let K (w : ℂ) := A w/w^(d+1)
  let B := secondSineRegularFactor d γ r
  have zRe (x y : ℝ) : (z x y).re = x := by simp [z,Complex.add_re,Complex.mul_re]
  have zIm (x y : ℝ) : (z x y).im = y := by simp [z,Complex.add_im,Complex.mul_im]
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : L < 0 := by norm_num [L]
  have hR : 0 < R := by norm_num [R]
  have hc : 0 < c := by norm_num [c]
  have hA (w : ℂ) (h : w.re ≤ R) : AnalyticAt ℂ A w :=
    analyticAt_initialSecondSineResidueNumerator d hγ (h.trans_lt (by norm_num [R]))
  have hPz (x y p : ℝ) : ‖z x y-(p:ℂ)‖^2 = (x-p)^2+y^2 := by
    simpa only [z,Complex.ofReal_re,Complex.ofReal_im,sub_zero] using norm_vertical_sub x y (p:ℂ)
  have hI (x : ℝ) (hx : x = L ∨ x = R) : Integrable (fun y : ℝ ↦ K (z x y)) := by
    have hxR : x ≤ R := hx.elim (fun h ↦ h ▸ by norm_num [L,R]) le_of_eq
    have hp₀ (p : ℝ) (hp : p = 0 ∨ p = 1) : c ≤ |x-p| := by
      rcases hx with h|h <;> rcases hp with e|e <;> norm_num [h,e,c,L,R,abs_sub_comm]
    have hZ (y : ℝ) : c ≤ ‖z x y‖ := by
      have h := Complex.abs_re_le_norm (z x y)
      rw [zRe] at h
      exact (show c ≤ |x| by simpa only [sub_zero] using hp₀ 0 (Or.inl rfl)).trans h
    have hC : Continuous (fun y : ℝ ↦ K (z x y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hA' := (hA (z x y) (by rwa [zRe])).continuousAt.comp_of_eq
        (show ContinuousAt (z x) y by unfold z; fun_prop) rfl
      have hD : ContinuousAt (fun t : ℝ ↦ (z x t)^(d+1)) y := by unfold z; fun_prop
      exact hA'.div hD (pow_ne_zero _ (norm_pos_iff.mp (hc.trans_le (hZ y))))
    let D (y : ℝ) := M*(c^2+y^2)⁻¹
    have hD : Integrable D := ((integrable_inv_sq_shift hc 0).const_mul M).congr
      (ae_of_all _ fun y ↦ by simp only [D,sub_zero])
    refine hD.mono' hC.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hW (p : ℝ) (hp : p = 0 ∨ p = 1) : ‖realPole p (z x y)‖^2 ≤ (c^2+y^2)⁻¹ := by
      have h := pow_le_pow_left₀ hc.le (hp₀ p hp) 2
      rw [sq_abs] at h
      rw [realPole,norm_inv,inv_pow,hPz]
      exact inv_anti₀ (by positivity) (by linarith)
    have hProd : ‖realPole 0 (z x y)‖*‖realPole 1 (z x y)‖ ≤ (c^2+y^2)⁻¹ := by
      nlinarith only [sq_nonneg (‖realPole 0 (z x y)‖-‖realPole 1 (z x y)‖),
        hW 0 (Or.inl rfl),hW 1 (Or.inr rfl)]
    have hNB := norm_secondSineRegularFactor_le d (r := r) hγ (by rw [zRe]; exact hxR)
      (show (1/4:ℝ) ≤ ‖z x y‖ from hZ y)
    change ‖K (z x y)‖ ≤ D y
    rw [show K (z x y) = B (z x y)*(realPole 0 (z x y)*realPole 1 (z x y)) from
      (secondSineRegularFactor_mul d γ r _).symm,norm_mul,norm_mul]
    exact mul_le_mul hNB hProd (by positivity) hM
  have hHor (σ : ℝ) (hσ : |σ| = 1) :
      Tendsto (fun n : ℕ ↦ ∫ x in L..R, K (z x (σ*(n:ℝ)))) atTop (𝓝 0) := by
    have hQ (x y p : ℝ) (hy : 0 < |y|) : ‖realPole p (z x y)‖ ≤ |y|⁻¹ := by
      rw [realPole,norm_inv]
      apply inv_anti₀ hy
      have h := Complex.abs_im_le_norm (z x y-(p:ℂ))
      simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,zIm] at h
      exact h
    have hLim : Tendsto (fun n : ℕ ↦ |R-L| * (M*((n:ℝ)⁻¹*(n:ℝ)⁻¹))) atTop (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul,mul_zero] using (((hi.mul hi).const_mul M).const_mul |R-L|)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hLim
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hσn : |σ*(n:ℝ)| = n := by rw [abs_mul,hσ,abs_of_nonneg (Nat.cast_nonneg _),one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_ |>.trans_eq (mul_comm _ _)
    intro x hx
    have hx' : x ≤ R := (uIoc_of_le (hL.le.trans hR.le) ▸ hx).2
    have hZ : (1/4:ℝ) ≤ ‖z x (σ*(n:ℝ))‖ := by
      have h := Complex.abs_im_le_norm (z x (σ*(n:ℝ)))
      rw [zIm,hσn] at h
      linarith
    rw [show K (z x (σ*(n:ℝ))) = B (z x (σ*(n:ℝ)))*
      (realPole 0 (z x (σ*(n:ℝ)))*realPole 1 (z x (σ*(n:ℝ)))) from
        (secondSineRegularFactor_mul d γ r _).symm,norm_mul,norm_mul]
    have hP (p : ℝ) := hQ x (σ*(n:ℝ)) p (by rw [hσn]; linarith)
    simp only [hσn] at hP
    exact mul_le_mul (norm_secondSineRegularFactor_le d hγ (by rw [zRe]; exact hx') hZ)
      (mul_le_mul (hP 0) (hP 1) (norm_nonneg _) (by positivity)) (by positivity) hM
  have hLeft : (∫ y : ℝ, K (z L y)) = 0 := by
    have hD : DifferentiableOn ℂ B {w | w.re ≤ L} := by
      intro w hw
      have hw' : w.re ≤ L := hw
      have hP (p : ℝ) (hp : 0 ≤ p) : AnalyticAt ℂ (realPole p) w :=
        analyticAt_realPole fun e ↦ by rw [e,Complex.ofReal_re] at hw'; linarith
      exact (analyticAt_const.mul ((((hP 0 le_rfl).mul (hP 1 zero_le_one)).pow d).mul
        (((hP γ (by linarith)).mul (hP (γ-1) (by linarith))).pow (d+1)))).differentiableAt.differentiableWithinAt
    have hB (w : ℂ) (hw : w.re ≤ L) : ‖B w‖ ≤ M := by
      have hZ := (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)
      change w.re ≤ -(1/4:ℝ) at hw
      exact norm_secondSineRegularFactor_le d hγ (by linarith) (by linarith)
    have hI₀ := integral_vertical_resolvents_mul_eq_zero hM hD hB 0 1 hL (hL.trans zero_lt_one)
    exact (integral_congr_ae (ae_of_all _ fun y ↦ (secondSineRegularFactor_mul d γ r (z L y)).symm)).trans hI₀
  have hRect := circleIntegral_div_pow_eq_verticalIntegral_sub A d hL hR hc
    (show L ≤ -c from le_rfl) (by norm_num [c,R] : c ≤ R) (fun w _ hw ↦ hA w hw)
    (hI L (Or.inl rfl)) (hI R (Or.inr rfl))
    (by simpa only [K,z,neg_one_mul,Complex.ofReal_neg,Complex.ofReal_natCast] using
      hHor (-1) (by norm_num))
    (by simpa only [K,z,one_mul,Complex.ofReal_natCast] using hHor 1 (by norm_num))
  have hAOn : DifferentiableOn ℂ A (closedBall 0 c) := by
    intro w hw
    rw [mem_closedBall,dist_zero_right] at hw
    exact (hA w ((Complex.re_le_norm _).trans (hw.trans (by norm_num [c,R])))).differentiableAt.differentiableWithinAt
  have hCirc := hAOn.circleIntegral_one_div_sub_center_pow_smul hc d
  have hCirc' : (∮ w in C(0,c), A w/w^(d+1)) =
      2*(Real.pi:ℂ)*I*(iteratedDeriv d A 0/(d.factorial:ℂ)) := by
    simpa only [sub_zero,smul_eq_mul,div_eq_mul_inv,one_mul,mul_assoc,mul_left_comm,mul_comm] using hCirc
  change I*((∫ y : ℝ, K (z R y))-(∫ y : ℝ, K (z L y))) = _ at hRect
  rw [hLeft,sub_zero,hCirc'] at hRect
  exact mul_left_cancel₀ I_ne_zero (hRect.trans (by ring))

/-- The same contour used for first-sine cancellation picks up a pole at
the next offset. At the second sine offset its integral is the Laurent
coefficient at (v=-1), with the normalization for vertical Lebesgue
integration. -/
theorem integral_initialLeftSecondSineResidue_eq (d : ℕ) {γ r : ℝ} (hγ : 2 ≤ γ) (hr : 0 < r) :
    let F := logGammaMellinFactor (fun _ : Fin (d+1) ↦ 0) (fun _ ↦ γ) r
    let v (y : ℝ) := ((-(1/4:ℝ)):ℂ)+(y:ℂ)*I
    (∫ y : ℝ, F (v y+2)/F (v y)) =
      2*(Real.pi:ℂ)*(iteratedDeriv d (initialSecondSineResidueNumerator d γ r) 0/(d.factorial:ℂ)) := by
  intro F v
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans
    (integral_initialSecondSineResidueNumerator_div_pow_eq d hγ)
  let w : ℂ := (((3/4:ℝ):ℂ)+(y:ℂ)*I)
  let z := v y
  let W := (w-1)*(w-(γ:ℂ))*w*(w-((γ-1:ℝ):ℂ))
  have hV : z.re = -(1/4:ℝ) := by simp [z,v,Complex.add_re,Complex.mul_re]
  have hWre : w.re = 3/4 := by simp [w,Complex.add_re,Complex.mul_re]
  have hWV : w = z+1 := by
    apply Complex.ext <;>
      norm_num [z,w,v,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]
  have hW : W ≠ 0 := by
    have hNe (l : ℝ) (hl : 1 ≤ l) : w-(l:ℂ) ≠ 0 := sub_ne_zero.mpr fun e ↦ by
      rw [e,Complex.ofReal_re] at hWre
      linarith
    have hw₀ : w ≠ 0 := fun e ↦ by rw [e,Complex.zero_re] at hWre; norm_num at hWre
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simpa only [Complex.ofReal_one] using hNe 1 le_rfl)
      (hNe γ (by linarith))) hw₀) (hNe (γ-1) (by linarith))
  have hF : F z ≠ 0 := logGammaMellinFactor_ne_zero_of_strip _ _ _ _
    (fun _ ↦ by rw [hV]; linarith) (fun _ ↦ by rw [hV]; norm_num)
    (fun _ e ↦ by have h := congrArg Complex.re e; rw [hV,Complex.ofReal_zero,Complex.zero_re] at h; norm_num at h)
  have hRec := logGammaMellinFactor_nat_add_mul (fun _ : Fin (d+1) ↦ (0:ℝ)) (fun _ ↦ γ)
    r hr z 2 (fun _ ↦ by rw [hV]; norm_num; linarith)
  have hEq : F (z+2)*W^(d+1) = (r:ℂ)^2*F z := by
    have hW' : W = (z*((γ:ℂ)-z-1))*((z+1)*((γ:ℂ)-z-1-1)) := by
      simp only [W,hWV,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    rw [hW',mul_pow]
    simpa only [F,Nat.cast_ofNat,Finset.prod_range_succ,Finset.prod_range_zero,
      Nat.cast_zero,Nat.cast_one,Complex.ofReal_zero,sub_zero,add_zero,one_mul,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hRec
  change F (z+2)/F z = initialSecondSineResidueNumerator d γ r w/w^(d+1)
  calc
    _ = (r:ℂ)^2*(W^(d+1))⁻¹ := by
      field_simp [hF,hW]
      rw [hEq,mul_comm]
    _ = _ := by
      simp only [initialSecondSineResidueNumerator,W,
        ← inv_pow,mul_inv,mul_pow,div_eq_mul_inv]
      ring

end HalfSpaceKPZ.Polymer
